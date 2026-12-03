import LibAoc.Cli
import Mathlib

abbrev InputData := List Nat

def prepare (inputLines : Array String) : InputData
  := inputLines.toList.filterMap fun line ↦ line.toNat?

def rawSampleInput := #[ "57", "57", "55", "57", "76", "78", "57", "45", "43", "78", "43", "76", "43", "78", "57", "45", "57", "76", "43", "43", "76", ]
def sampleInput := prepare rawSampleInput

def counts [DecidableEq α] (l : List α) : List (α × Nat) :=
  l.dedup.map fun elt ↦ (elt, l.count elt)

def rankByCount [DecidableEq α] (l : List α) : List α :=
  counts l |>.mergeSort (fun (_, ca) (_, cb) ↦ ca ≥ cb) |>.map Prod.fst

#eval counts sampleInput
#eval rankByCount sampleInput

def part1 (input : InputData) : Nat :=
  rankByCount input |>.take 3 |>.prod

#eval part1 sampleInput

def part2 (input : InputData) : Nat :=
  rankByCount input |>.reverse |>.take 3 |>.prod

#eval part2 sampleInput

def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepare part1 part2

-- let's prove that part1 is a correct solution for well-behaved inputs
section Correctness

open List
variable {α : Type*} [DecidableEq α]

-- predicate: mc is size n subset of l
structure SubN (n : Nat) (l mc : List α) : Prop where
  length_eq : mc.length = n
  nodup : mc.Nodup
  subset : mc ⊆ l

def MostCommon (l mc : List α) : Prop
  := ∀ a, ∀ b ∈ mc, a ∉ mc → l.count a ≤ l.count b

def StrictMostCommon (l mc : List α) : Prop
  := ∀ a, ∀ b ∈ mc, a ∉ mc → l.count a < l.count b

structure MostCommonN (n : Nat) (l mc : List α) : Prop where
  subn : SubN n l mc
  mostCommon : MostCommon l mc

structure StrictMostCommonN (n : Nat) (l mc : List α) : Prop where
  subn : SubN n l mc
  strictMostCommon : StrictMostCommon l mc

lemma StrictMostCommon.weaken {l mc : List α} (h : StrictMostCommon l mc) : MostCommon l mc := by
  unfold MostCommon
  intro b a ha hb
  have := h b a ha hb
  exact le_of_lt this

lemma StrictMostCommonN.weaken {n : Nat} {l mc : List α} (h : StrictMostCommonN n l mc) : MostCommonN n l mc
  := ⟨ h.subn, h.strictMostCommon.weaken ⟩

lemma SubN.min_length {n : Nat} {l mc : List α} (h : SubN n l mc) :
    l.dedup.length ≥ n := by
  have subperm : Subperm mc l.dedup := by
    apply subperm_of_subset h.nodup
    trans l
    · exact h.subset
    · exact subset_dedup l
  rw [←h.length_eq]
  exact subperm.length_le

lemma nodup_shorter_list_witness {l1 l2 : List α}
    (hshorter : length l1 < length l2) (hnodup : l2.Nodup)
    : ∃ a ∈ l2, a ∉ l1 := by
  by_contra hall
  push Not at hall
  have h : Subperm l2 l1 := hnodup.subperm hall
  have : length l2 ≤ length l1 := h.length_le
  omega

theorem strictMostCommon_uniqueness {n : Nat} {l mc mc' : List α}
    (hmcStrict : StrictMostCommonN n l mc) (hmc' : MostCommonN n l mc') : mc ~ mc' := by
  have mc_length : length mc = n := hmcStrict.subn.length_eq
  have mc'_length : length mc' = n := hmc'.subn.length_eq
  have mc_nodup : mc.Nodup := hmcStrict.subn.nodup
  have mc'_nodup : mc'.Nodup := hmc'.subn.nodup

  have length_le : length mc' ≤ length mc := by omega

  have mc_subset_mc' : mc ⊆ mc' := by
    intro a a_in_mc
    by_contra a_notin_mc'
    have h : ∃ b ∈ mc', b ∉ (mc.erase a) := by
      apply nodup_shorter_list_witness _ mc'_nodup
      rw [mc'_length, ←mc_length]
      rw [List.length_erase_of_mem a_in_mc]
      have hpos := List.length_pos_of_mem a_in_mc
      omega
    obtain ⟨ b, b_in_mc', b_notin_mc_erase_a ⟩ := h
    have a_neq_b : a ≠ b := by by_contra e ; rw [←e] at b_in_mc' ; tauto
    have b_notin_mc : b ∉ mc := by rwa [List.mem_erase_of_ne a_neq_b.symm] at b_notin_mc_erase_a
    have ca_le_cb := hmc'.mostCommon a b b_in_mc' a_notin_mc'
    have cb_lt_ca := hmcStrict.strictMostCommon b a a_in_mc b_notin_mc
    omega

  have mc_subperm_mc' : Subperm mc mc' := subperm_of_subset mc_nodup mc_subset_mc'
  exact Subperm.perm_of_length_le mc_subperm_mc' length_le

-- Input for part1 is wellbehaved if it has 3 strictly most common numbers, otherwise the problem as stated would admit multiple/no solutions
-- (i.e. [], [1, 2, 3, 4, 5, 6] are not wellbehaved.)
def Wellbehaved (input : List Nat) : Prop := ∃ t, StrictMostCommonN 3 input t

-- equivalent definition of rankByCount which is easier to reason about
lemma rankByCount_simp (input : List α) :
    rankByCount input = input.dedup.mergeSort (fun a b ↦ input.count a ≥ input.count b) := by
  rw [rankByCount, counts]
  simp [map_mergeSort, map_map, Function.comp_def, map_id_fun']

lemma rankByCount_perm (input : List α) : (rankByCount input) ~ input.dedup := by
  rw [rankByCount_simp]
  exact List.mergeSort_perm _ _

lemma rankByCount_take_length (input : List α) (n : Nat) (h : input.dedup.length ≥ n) :
    (rankByCount input |>.take n).length = n := by
  have le_gt : (rankByCount input).length ≥ n := by rwa [(rankByCount_perm input).length_eq.symm] at h
  exact length_take_of_le le_gt

lemma rankByCount_Nodup (input : List α) : Nodup (rankByCount input) :=
  (rankByCount_perm input).nodup_iff.mpr input.nodup_dedup

lemma rankByCount_take_subset (input : List α) (n : Nat) :
    take n (rankByCount input) ⊆ input := by
  calc
    (rankByCount input |>.take n) ⊆ rankByCount input := take_subset n _
    _ ⊆ input.dedup := (rankByCount_perm input).subset
    _ ⊆ input := dedup_subset input

lemma rankByCount_take_is_SubN (input : List α) (n : Nat) (h : input.dedup.length ≥ n) :
    SubN n input (rankByCount input |>.take n) := by
  constructor
  · exact (rankByCount_take_length _ _ h)
  · exact (rankByCount_Nodup input).take
  · exact (rankByCount_take_subset _ _)

lemma rankByCount_sorted_by_count (input : List α) :
    (rankByCount input).Pairwise (fun a b ↦ input.count a ≥ input.count b) := by
  rw [rankByCount_simp]
  apply pairwise_mergeSort'

lemma rankByCount_take_is_MostCommon (input : List α) (n : Nat) :
    MostCommon input (rankByCount input |>.take n) := by
  intro b a a_in b_notin
  have hsbc := rankByCount_sorted_by_count input
  have hsplit := (take_append_drop n (rankByCount input)).symm
  set top := take n (rankByCount input)
  set bottom := drop n (rankByCount input)
  by_cases hb : b ∈ bottom
  · rw [hsplit, pairwise_append] at hsbc
    obtain ⟨-, -, hcross ⟩ := hsbc
    apply hcross <;> assumption

  · have hb' : b ∉ (top ++ bottom) := by simp [b_notin, hb]
    have hperm := rankByCount_perm input
    have countb : input.count b = 0 := by
      rw [←hsplit, hperm.mem_iff, List.mem_dedup] at hb'
      exact List.count_eq_zero_of_not_mem hb'
    have a_in_input := rankByCount_take_subset input n a_in
    have counta : input.count a > 0 := List.count_pos_iff.mpr a_in_input
    omega

lemma rankByCount_take_is_MostCommonN (input : List α) (n : Nat) (h : input.dedup.length ≥ n) :
    MostCommonN n input (rankByCount input |>.take n) := ⟨ rankByCount_take_is_SubN input n h, rankByCount_take_is_MostCommon input n ⟩

theorem part1_correct {input mc: List Nat} (h : Wellbehaved input) (hmc : MostCommonN 3 input mc) :
    part1 input = mc.prod := by
  obtain ⟨ w, hw ⟩ := h
  have hmin : input.dedup.length ≥ 3 := hw.subn.min_length
  unfold part1
  have := rankByCount_take_is_MostCommonN input 3 hmin
  set w' := take 3 (rankByCount input)
  have perm1 : w ~ w' := by apply strictMostCommon_uniqueness <;> assumption
  have perm2 : w ~ mc := by apply strictMostCommon_uniqueness <;> assumption
  have perm : w' ~ mc := perm1.symm.trans perm2
  exact perm.prod_nat

end Correctness

