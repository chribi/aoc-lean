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

-- step seed (n+1) := step seed n ++ reverse (step seed n)[n .. n + n + 1]
-- length (step seed n) = length seed + n*(n+1)/2

def triMin (n : Nat) : Nat
  := (Nat.sqrt (8 * n + 1) + 1) / 2

#eval List.range 10 |>.map triMin

lemma triMin_lower (n : Nat) : (triMin n - 1) * (triMin n) / 2 ≤ n := by
  unfold triMin
  have lpos : Nat.sqrt (8 * n + 1) > 0 := Nat.sqrt_pos.mpr (by omega)
  have lsq : Nat.sqrt (8 * n + 1) * Nat.sqrt (8 * n + 1) ≤ 8 * n + 1 := Nat.sqrt_le _
  generalize hl : Nat.sqrt (8 * n + 1) = l at lpos lsq
  generalize hk : (l + 1) / 2 = k
  have kpos : k > 0 := by omega
  apply Nat.div_le_of_le_mul
  have : (2 * k) * (2 * k) ≤ (l + 1) * (l + 1) := by apply Nat.mul_self_le_mul_self (by omega)
  have h4ksq : 4 * k * k ≤ 8 * n + 1 + 2 * l + 1 := by linarith
  have := by calc
    4 * ((k - 1) * k) = 4 * k * k - 4 * k := by simp [Nat.mul_assoc, Nat.mul_sub, Nat.sub_mul]
    _ ≤ 8 * n + 1 + 2 * l + 1 - 4 * k := Nat.sub_le_sub_right h4ksq _
    _ = 8 * n + 1 + 2 * l + 1 - 4 * ((l + 1) / 2) := by rw [←hk]
    _ ≤ 8 * n + 2 := by omega
  omega

lemma triMin_pos (n : Nat) : triMin n > 0 := by
  unfold triMin
  have : (8 * n + 1).sqrt > 0 := Nat.sqrt_pos.mpr (by omega)
  omega

-- min k where length (step seed k) > n
def stepOf (seedSize n : Nat) : Nat :=
  if n < seedSize then 0 else triMin (n - seedSize)

lemma kBound (k : Nat) (s : Nat) (hMin : s ≥ 2) :
    s + k * (k + 1) / 2 > 2 * k := by
  induction k with
  | zero => omega
  | succ l ha =>
    have h := Nat.triangle_succ (l + 1)
    simp [Nat.mul_comm] at h
    omega

-- index into infinite expansion of the seed.
def expand (seed : Array Char) (hSize : seed.size ≥ 2) (n : Nat) : Char :=
  if h : n < seed.size then
    seed[n]
  else
    let k := stepOf seed.size n - 1
    let i' := n - k * (k + 1) / 2 - seed.size
    let n' := 2 * k - i'
    expand seed hSize n'
  termination_by n
  decreasing_by
    have hk : k = stepOf seed.size n - 1 := rfl
    have hn : n = seed.size + k * (k + 1) / 2 + i' := by
      simp[stepOf, h] at hk
      have kPos := triMin_pos (n - seed.size)
      have triK : k * (k + 1) / 2 ≤ n - seed.size := by
        simp[hk, Nat.sub_add_cancel kPos]
        exact triMin_lower (n - seed.size)
      omega
    rw [←hk, hn]
    simp +arith
    have := kBound k seed.size hSize
    omega

def solve (p :  InputData) : String :=
  List.range' (p.start - 1) (p.length) |>.map (expand p.seed p.valid) |> String.ofList

def part1 := solve
def part2 (input : InputData) : String := solve { input with start := input.start + 100000000000000 }

def sample : InputData := .mk "abcde".toList.toArray 60 8 (by decide)

#guard part1 sample = "dceacbed"
#guard part2 sample = "edebcaac"

def main : List String → IO UInt32 := LibAoc.Cli.aocMain' prepare part1 part2
