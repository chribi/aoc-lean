import LibAoc.Cli
import LibAoc.Parse
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

open LibAoc.Parse

structure InputData where
  seed : Array Char
  start : Nat
  length : Nat
  valid : seed.size ≥ 2
  deriving Repr

def prepare (input : Array String) : Option InputData := do
  let seed ← (·.toList.toArray) <$> (input[0]? <&> words >>= (·[1]?)) -- that syntax though ...
  let start ← input[1]? <&> getNats >>= (·[0]?)
  let length ← input[2]? <&> getNats >>= (·[0]?)
  if h : seed.size ≥ 2 then
    return .mk seed start length h
  else
    none

def triMin (n : Nat) : Nat
  := (Nat.sqrt (8 * n + 1) + 1) / 2

-- First expansion step where length > i
def stepOf (seedSize i : Nat) : Nat :=
  if i < seedSize then 0 else triMin (i - seedSize)

-- length of expansion with seed.size = s after n steps
abbrev explen (s n : Nat) := s + n * (n + 1) / 2

section TerminationArgument

lemma triMin_spec (n : Nat) :
    ∃ k, triMin n = k + 1 ∧ k * (k + 1) ≤ 2 * n ∧ 2 * n < (k + 1) * (k + 2) := by
  have sq_low := Nat.sqrt_le (8 * n + 1)
  have sq_high := Nat.lt_succ_sqrt (8 * n + 1)
  have lpos : Nat.sqrt (8 * n + 1) > 0 := Nat.sqrt_pos.mpr (by omega)
  unfold triMin at *
  generalize Nat.sqrt (8 * n + 1) = l at *
  obtain ⟨k, rfl | rfl⟩ : ∃ k, l = 2*k + 1 ∨ l = 2*k + 2 := ⟨(l-1) / 2, by omega⟩
  <;> refine ⟨k, by omega, ?_⟩
  <;> exact ⟨by nlinarith, by nlinarith⟩

lemma triMin_pos (n : Nat) : triMin n > 0 := by
  obtain ⟨k, hk, _⟩ := triMin_spec n
  omega

lemma triMin_lower (n : Nat) : (triMin n - 1) * (triMin n) / 2 ≤ n := by
  obtain ⟨k, hk, lo, hi⟩ := triMin_spec n
  simp only [hk, Nat.add_sub_cancel]
  omega

lemma triMin_upper (n : Nat) : (triMin n) * (triMin n + 1) / 2 > n := by
  obtain ⟨k, hk, lo, hi⟩ := triMin_spec n
  simp only [hk]
  have prod_even := (Nat.even_mul_succ_self (k + 1)).two_dvd
  exact (Nat.lt_div_iff_mul_lt' prod_even n).mpr hi

lemma explen_succ {n : Nat} : explen s (n + 1) = explen s n + (n + 1) := by
  simp [explen, Nat.add_assoc]
  simpa [Nat.mul_comm] using (Nat.triangle_succ (n+1))

lemma two_mul_lt_explen (s n : Nat) (h : s ≥ 2 := by omega) :
    2 * n < explen s n := by
  induction n with
  | zero => unfold explen ; omega
  | succ m ih =>
    have : s ≤ explen s m := by unfold explen ; omega
    rw [explen_succ]
    omega

lemma stepOf_lower {s i : Nat} (h : i ≥ s) :
    explen s (stepOf s i - 1) ≤ i := by
  have := triMin_lower (i - s)
  rw [explen, stepOf, ite_eq_right (by omega), Nat.sub_add_cancel (triMin_pos _)]
  omega

-- The - 1 + 1 looks a bit stupid but makes usage easier, as we
-- use `stepOf s i - 1` everywhere
lemma stepOf_upper {s i : Nat} (h : i ≥ s) :
    i < explen s (stepOf s i - 1 + 1) := by
  have tu := triMin_upper (i - s)
  rw [explen, stepOf, ite_eq_right (by omega), Nat.sub_add_cancel (triMin_pos _)]
  omega

end TerminationArgument

-- index into infinite expansion of the seed.
def expand (seed : Array Char) (hSize : seed.size ≥ 2) (i : Nat) : Char :=
  if h : i < seed.size then
    seed[i]
  else
    let n := stepOf seed.size i - 1
    let j := i - explen seed.size n -- pos relative to expansion segment
    let i' := 2 * n - j
    expand seed hSize i'
  termination_by i
  decreasing_by
    calc
      2 * n - j
        ≤ 2 * n := by omega
      _ < explen seed.size n := two_mul_lt_explen seed.size n
      _ ≤ i := stepOf_lower (by omega)

def solve (p :  InputData) : String :=
  List.range' (p.start - 1) (p.length) |>.map (expand p.seed p.valid) |> String.ofList

def part1 := solve
def part2 (input : InputData) : String :=
  solve { input with start := input.start + 100000000000000 }

def sample : InputData := .mk "abcde".toList.toArray 60 8 (by decide)

#guard part1 sample = "dceacbed"
#guard part2 sample = "edebcaac"

def main : List String → IO UInt32 := LibAoc.Cli.aocMain' prepare part1 part2

section Correctness

-- Define the actual expansion as explained in the task description

def expand_full (seed : List Char) (n : Nat) : List Char :=
  match n with
  | 0 => seed
  | m + 1 =>
    expand_full seed m ++ ((expand_full seed m).drop m |>.take (m + 1) |>.reverse)

lemma expand_full_length (seed : List Char) (n : Nat) (h : seed.length ≥ 2 := by omega) :
    (expand_full seed n).length = explen seed.length n := by
  induction n with
  | zero => simp [expand_full]
  | succ n ih =>
    have : 2 * n < explen seed.length n := two_mul_lt_explen seed.length n
    simp [explen_succ, expand_full, ih]
    omega

lemma expand_full_prefix (h : m ≤ n) :
    expand_full seed m <+: expand_full seed n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

def ExpandsAt (seed : List Char) (i : Nat) (c : Char) : Prop :=
  ∃ (n : Nat) (h : i < (expand_full seed n).length), (expand_full seed n)[i] = c

lemma ExpandsAt.unique (hc : ExpandsAt seed i c) (hc' : ExpandsAt seed i c') :
    c = c' := by
  obtain ⟨ n, hi, hec ⟩ := hc
  obtain ⟨ n', hi', hec' ⟩ := hc'
  wlog ho : n ≤ n' generalizing n n' c c' with H
  · exact (H n' hi' hec' n hi hec (by omega)).symm
  · have hprefix := expand_full_prefix ho (seed := seed)
    have at_i_eq := hprefix.getElem hi
    grind

lemma ExpandsAt.of_seed (seed : List Char) (i : Nat) (hi : i < seed.length) :
    ExpandsAt seed i seed[i] := by
  use 0
  simpa [expand_full]

-- main reduction lemma: can calculate i'th element by reducing to (2 * n - (i - explen seed.length n))
theorem ExpandsAt.of_reduced
    (iLow : i ≥ explen seed.length n)
    (iHigh : i < explen seed.length (n + 1))
    (hc : ExpandsAt seed (2 * n - (i - explen seed.length n)) c)
    (h : seed.length ≥ 2 := by omega) :
    ExpandsAt seed i c := by
  have hlen := expand_full_length seed n
  have hlensucc := expand_full_length seed (n+1)
  have hbound := two_mul_lt_explen seed.length n
  set j := 2 * n - (i - explen seed.length n) with hj
  have expAtReduced : ExpandsAt seed j _ := ⟨n, by omega, rfl⟩
  obtain rfl := hc.unique expAtReduced
  have expAtI : ExpandsAt seed i _ := ⟨ n + 1, by omega, rfl ⟩
  suffices eq : (expand_full seed (n+1))[i] = (expand_full seed n)[j] by rwa [eq] at expAtI
  simp [expand_full, List.getElem_append_right (hlen ▸ iLow)]
  congr 1
  have iHigh' : i < explen seed.length n + n + 1 := explen_succ ▸ iHigh
  omega

theorem expand_correct (seed : List Char) (h : seed.length ≥ 2) (i : Nat) :
    ExpandsAt seed i (expand seed.toArray h i) := by
  fun_induction expand seed.toArray h i with
  | case1 i hi =>
    simpa using ExpandsAt.of_seed seed i hi
  | case2 i hi n j i' ih =>
    replace hi : i ≥ seed.length := by simpa using hi
    exact ExpandsAt.of_reduced (stepOf_lower hi) (stepOf_upper hi) ih

theorem ExpandsAt_iff (seed : Array Char) (h : seed.size ≥ 2) (i : Nat) (c : Char) :
    ExpandsAt seed.toList i c ↔ expand seed h i = c := by
  have correctness := expand_correct seed.toList h i
  simp only [Array.toArray_toList] at correctness
  constructor
  · exact fun e ↦ correctness.unique e
  · exact fun eq ↦ eq ▸ correctness

end Correctness
