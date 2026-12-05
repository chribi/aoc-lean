import LibAoc.Cli

import Mathlib.Data.List.Forall2

abbrev Barcode := List Char
abbrev Program := List Char
abbrev InputData := Array Barcode

-- Simplify all the p[i % l] headache:
-- lean want's proof that indexed access is valid, but can not automatically
-- derive it for p[i % length p] expressions, so I would need to write
-- p[i % length p]'(by some proof terms).
-- By extending the get_elem_tactic, we can give some additional options
-- for autoderiving these proof terms from the context, and avoid alternative hacks
-- via additional functions or Fin.ofNat
local macro_rules
  | `(tactic| get_elem_tactic_extensible) =>
    `(tactic| (apply Nat.mod_lt; first
        | exact Nat.pos_of_neZero _
        | exact List.length_pos_iff.mpr (by assumption)
        | omega ))

def prepare (inputLines : Array String) : InputData := inputLines.map String.toList

-- Try to make a program of length l for barcode bc
def mkProgram' (bc : Barcode) (l : Nat) [NeZero l] : Option Barcode :=
  let start : Vector Char l := Vector.replicate l '?'
  Vector.toList <$> bc.zipIdx.foldlM update start
  where
    update (p : Vector Char l) (c : Char × Nat) : Option (Vector Char l) :=
      let i := c.2 % l
      if p[i] = c.1 ∨ c.1 = '?' then
        some p
      else if p[i] = '?' then
        some <| p.set i c.1
      else
        none

-- universal mkProgram that also handles corner cases bc = [] / l = 0
def mkProgram (bc : Barcode) (l : Nat) : Option Barcode :=
  if bc = [] then
    some []
  else if h : l = 0 then
    none
  else
    haveI : NeZero l := ⟨h⟩
    mkProgram' bc l

#eval mkProgram "rgbrgb".toList 3
#eval mkProgram "??rg???".toList 3

def bestProgram (bc : Barcode) : Program :=
  List.range bc.length |>.findSome? (mkProgram bc) |>.getD bc

def bestProgramLength (bc : Barcode) : Nat := (bestProgram bc).length

#eval bestProgram "rgbrgbrgbr".toList
#eval bestProgram "?rv".toList
#eval bestProgram "o??v???y".toList
#eval bestProgram "o??v???y".toList
#eval bestProgram "??bg?v??".toList
#eval bestProgram "??b?????".toList
#eval bestProgram "???".toList

def part1 (input : InputData) : Int := input.map bestProgramLength |>.sum
def part2 (input : InputData) : Nat := input.toList.flatten |> bestProgramLength
def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepare part1 part2

section Correctness

-- Definitions

-- A printed Char matches a barcode char c if they are the same, or the
-- barcode char is illegible ('?')
abbrev Match (p c : Char) := c = p ∨ c = '?'

-- A printed barcode p matches the barcode bc if
-- it has the same length and all Chars match pairwise
abbrev Matches (p : Barcode) (bc : Barcode) : Prop :=
  -- note: List.Forall₂ implies same length
  List.Forall₂ Match p bc

-- helper definition for program output truncated to some length
-- note: this does not really work for empty programs, this is handled via p ≠ [] assumption in proofs
def programOutput (p : Program) (l : Nat)
  := List.replicate l p |>.flatten.take l

-- A program p produces bc if its programOutput of length (bc.length) matches the barcode
def Produces (p : Program) (bc : Barcode) : Prop :=
  Matches (programOutput p bc.length) bc

-- The correct solution for finding barcodes must be
-- · valid, i.e. give programs that actually produce the given barcode
-- · optimal, i.e. must produce a program of minimal length
structure CorrectSolution (f : Barcode → Program) : Prop where
  valid : ∀ barcode, Produces (f barcode) barcode
  optimal : ∀ barcode prog, Produces prog barcode → (f barcode).length ≤ prog.length

instance : Std.Refl Match where
  refl := by tauto

instance : Std.Refl Matches where
  refl := List.forall₂_refl

-- Lemmas
@[simp] lemma programOutput_length (p : Program) (l : Nat) (hNotEmpty : p ≠ []) :
    (programOutput p l).length = l := by
  unfold programOutput
  apply List.length_take_of_le
  rw [show (List.replicate l p).flatten.length = l * p.length by simp]
  rw [←List.length_pos_iff] at hNotEmpty
  exact Nat.le_mul_of_pos_right _ hNotEmpty

lemma getElem_flatten_replicate (p : List α) (k i : Nat)
    (h1 : i < (List.replicate k p).flatten.length)
    (h2 : p.length > 0) :
    (List.replicate k p).flatten[i] = p[i % p.length] := by
  induction k generalizing i with
  | zero => simp at h1
  | succ k' ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hside : i < p.length
    · simp only [List.getElem_append_left hside, Nat.mod_eq_of_lt hside]
    · rw [Nat.not_lt] at hside
      simp only [List.getElem_append_right hside]
      rw [ih]
      congr 1
      simp [Nat.mod_eq_sub_mod hside]

--set_option pp.explicit true in
lemma programOutput_get (p : Program) (l i: Nat)
    (hNonEmpty : p ≠ []) (h : i < (programOutput p l).length) :
    (programOutput p l)[i] = p[i % p.length] := by
  have hPosLength : p.length > 0 := List.length_pos_iff.mpr hNonEmpty
  unfold programOutput at *
  rw [List.getElem_take]
  apply getElem_flatten_replicate ; assumption

lemma produces_of_empty (h : Produces p bc) (hEmpty : p = []) : bc = [] := by
  unfold Produces Matches at h
  have hLen:= h.length_eq
  simpa [hEmpty, programOutput] using hLen.symm

lemma produces_for_empty (p : Program) : Produces p [] := by
  unfold Produces Matches
  apply List.forall₂_of_length_eq_of_get
  · by_cases h : p ≠ []
    · exact programOutput_length p [].length h
    · simp [programOutput]
  · intro i h1 h2
    simp [List.length_nil] at h2

lemma produces_refl (xs : Program) : Produces xs xs := by
  unfold Produces
  have : programOutput xs (xs.length) = xs := by
    unfold programOutput
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.length_cons, List.replicate_succ]
      simp
  rw [this]
  exact refl _

instance : Std.Refl Produces := ⟨produces_refl⟩

theorem produces_iff (pNotEmpty : p ≠ []) : (Produces p bc) ↔ ∀ i (h : i < bc.length), Match p[i % p.length] bc[i] := by
  unfold Produces Matches
  constructor
  -- show →
  · intro hProduces i iBound
    have hAll := (List.forall₂_iff_get.mp hProduces).2
    have : (programOutput p bc.length).length = bc.length := programOutput_length _ _ pNotEmpty
    have hi : i < (programOutput p bc.length).length := by omega
    have heq := hAll i hi iBound
    unfold Match at heq
    cases heq with
    | inr hWildcard => simp only [List.get_eq_getElem] at hWildcard ; exact .inr hWildcard
    | inl hExact =>
      left
      have hi : i < (programOutput p bc.length).length := by simp [programOutput_length _ _ pNotEmpty] ; exact iBound
      have output_eq := programOutput_get p bc.length i pNotEmpty hi
      simp only [List.get_eq_getElem] at hExact
      simp [hExact, output_eq]
  -- show ←
  · intro hElems
    apply List.forall₂_of_length_eq_of_get
    · exact programOutput_length p bc.length pNotEmpty
    · intro j hjBoundL hjBoundR
      unfold Match
      obtain jMatch := hElems j hjBoundR
      have output_eq  := programOutput_get p bc.length j pNotEmpty hjBoundL
      simp only [List.get_eq_getElem, output_eq]
      exact jMatch

-- Refines p to q if q only fills '?' of p
def Refines (p q : Vector Char l) : Prop := ∀ i (h : i < l), p[i] = q[i] ∨ p[i] = '?'

lemma Refines.refl (p : Vector Char l) : Refines p p := by
  intro i ih
  exact .inl rfl

lemma Refines.trans {p q r : Vector Char l} (pq : Refines p q) (qr : Refines q r) : Refines p r := by
  intro i ih
  have pq := pq i ih
  have qr := qr i ih
  cases pq with
  | inl pql => rwa [pql]
  | inr pqr => exact .inr pqr

lemma refines_preserves_match {h : i < l} {p q : Vector Char l} (r: Refines p q) (m : Match p[i] c) :
    Match q[i] c := by
  unfold Refines at r
  have refines_at_i := r i h
  unfold Match at *
  cases refines_at_i with
  | inl eq => simpa [eq] using m
  | inr eq =>
      rw [eq, or_self] at m
      exact Or.inr m

lemma update_refines (p q: Vector Char l) [NeZero l] (c : Char × Nat)
    (h: mkProgram'.update l p c = some q) :
    Refines p q := by
  simp only [mkProgram'.update] at h
  intro j hj
  split_ifs at h with h1 h2
  · simp_all -- p = q => trivial
  · cases h
    by_cases hm : j = c.snd % l
    · right
      simp only [←hm] at h2
      assumption
    · left
      rw [Vector.getElem_set_ne]
      tauto

lemma update_matches (p q: Vector Char l) [NeZero l] (c : Char × Nat)
    (h: mkProgram'.update l p c = some q) :
    Match q[c.2 % l] c.1 := by
  unfold Match
  simp only [mkProgram'.update] at h
  split_ifs at h with h1 h2 <;> simp only [Option.some_inj] at h
  · cases h1 <;> simp_all
  · left
    rw [←h]
    simp

lemma foldM_update_refine_match (p q : Vector Char l) [NeZero l] (cs : List (Char × Nat))
    (h : cs.foldlM (mkProgram'.update l) p = some q) :
    Refines p q ∧ ∀ c ∈ cs, Match q[c.2 % l] c.1 := by
  induction cs generalizing p with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some_inj] at h
    subst h
    exact ⟨ Refines.refl _, List.forall_mem_nil _⟩
  | cons c cs ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind] at h
    obtain ⟨init, hInit, hTail⟩ := Option.bind_eq_some_iff.mp h
    have init_refines := update_refines p init c hInit
    specialize ih init hTail
    refine ⟨ Refines.trans init_refines ih.1, ?_ ⟩
    intro c' hc'
    simp only [List.mem_cons] at hc'
    cases hc' with
    | inl isHead =>
      rw [isHead]
      have init_matches := update_matches p init c hInit
      exact refines_preserves_match ih.1 init_matches
    | inr isTail => exact ih.2 c' isTail

lemma mem_zipIdx {xs : List α} (h : i < xs.length) : (xs[i], i) ∈ xs.zipIdx := by
  apply List.mem_zipIdx_iff_getElem?.mpr ; simp

theorem mkProgram_simp_nontriv (h1 : bc ≠ []) (h2 : l ≠ 0) :
    mkProgram bc l = @mkProgram' bc l ⟨h2⟩ := by
      unfold mkProgram
      simp [h1, h2]

theorem mkProgram_valid_nontriv (h : mkProgram bc l = some s) (h1 : bc ≠ []) (h2 : l ≠ 0) :
    Produces s bc := by
  have : NeZero l := ⟨h2⟩
  rw [mkProgram_simp_nontriv h1 h2, mkProgram', Option.map_eq_map, Option.map_eq_some_iff] at h
  obtain ⟨s', hs', s'toList⟩ := h
  obtain ⟨-, hMatch⟩ := foldM_update_refine_match _ _ _ hs'
  have sLength : s.length = l := by simp only [←s'toList, Vector.length_toList]
  have hNotEmpty : s ≠ [] := by simp only [←List.length_pos_iff, sLength] ; omega
  apply (produces_iff hNotEmpty).mpr
  intro i ih
  have memZip : (bc[i], i) ∈ bc.zipIdx := mem_zipIdx ih
  obtain iMatch := hMatch _ memZip
  simpa [←s'toList]

-- the trivial cases where l = 0 / bc = [] also hold
theorem mkProgram_valid (h : mkProgram bc l = some s) :
    Produces s bc := by
  have hsimp := h
  simp only [mkProgram] at hsimp
  split_ifs at hsimp with h1 h2
  · rw [h1] ; exact produces_for_empty _
  · exact mkProgram_valid_nontriv h h1 h2

-- Final validity theorem
theorem bestProgram_valid (barcode : Barcode) :
    Produces (bestProgram barcode) barcode := by
  set s := bestProgram barcode with hs
  simp only [bestProgram, Option.getD] at hs
  split at hs
  · rename_i _ s' hs'
    simp [List.findSome?_eq_some_iff] at hs'
    obtain ⟨_, l, _, hl, _⟩ := hs'
    rw [←hs] at hl
    exact mkProgram_valid hl
  · rw [hs]
    exact refl _

-- optimality lemmas

lemma foldM_update_generic [NeZero l] (p init : Vector Char l) (h : Refines init p)
    (cs : List (Char × Nat)) (pProd : ∀ c ∈ cs, Match p[c.2 % l] c.1) :
    ∃ s, cs.foldlM (mkProgram'.update l) init = some s ∧ Refines s p := by
  induction cs generalizing init with
  | nil => simpa
  | cons x xs tail_ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff]
    obtain ⟨a, ha, href⟩ : ∃ a, mkProgram'.update l init x = some a ∧ Refines a p:= by
      simp only [mkProgram'.update]
      have initx := h (x.snd % l) (by get_elem_tactic)
      split_ifs with h1 h2
      · use init
      · refine ⟨_, rfl, ?_⟩
        intro i hi
        by_cases hi' : i = x.snd % l
        · have mpx : Match p[x.snd % l] x.fst := pProd x (by simp)
          simpa [hi'] using mpx
        · rw [Vector.getElem_set_ne _ _ (by omega)]
          exact h i ‹_›
      · exfalso ; grind
    rw [List.forall_mem_cons] at pProd
    obtain ⟨s, hs, hsref ⟩ := tail_ih a href pProd.2
    refine ⟨ s, ?_, hsref ⟩
    use a

lemma mkProgram_eq_some_if_exists {b p : Barcode} (h: Produces p b) :
    ∃ s, mkProgram b (p.length) = some s := by
  by_cases hb : b = []
  · simp [hb, mkProgram]
  · have hp : p ≠ [] := by exact mt (produces_of_empty h) hb
    have : NeZero p.length := ⟨ by simpa using hp ⟩
    rw [mkProgram_simp_nontriv hb (by simpa)]
    simp only [mkProgram', Option.map_eq_map, Option.map_eq_some_iff, existsAndEq, and_true]
    set init := Vector.replicate p.length '?' with hInit
    set pVec : Vector Char p.length := ⟨ p.toArray, by simp ⟩ with hpVec
    have ref : Refines init pVec := by intro i ih ; simp_all
    have pProd : ∀ c ∈ b.zipIdx, Match pVec[c.snd % List.length p] c.fst := by
      rw [produces_iff hp] at h
      intro c ch
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at ch
      obtain ⟨ hBound, bi ⟩ := ch
      have h_at_c := h c.snd hBound
      rw [bi] at h_at_c
      simpa [hpVec] using h_at_c
    obtain ⟨s, hs⟩ := (foldM_update_generic pVec init ref b.zipIdx pProd)
    use s
    exact hs.1

-- prove s.length ≤ l instead of s.length = l to avoid excluding corner cases, this suffices for final proof
lemma mkProgram_length (h : mkProgram b l = some s) : s.length ≤ l := by
  unfold mkProgram at h
  split_ifs at h
  · simp_all
  · simp only [mkProgram', Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨ s', _, hs' ⟩ := h
    simp [←hs']

theorem bestProgram_optimal (bc p : Barcode) (h : Produces p bc) :
    (bestProgram bc).length ≤ p.length := by
  -- mkProgram will give a program p' of length ≤ p.length
  obtain ⟨ p', hp' ⟩ := mkProgram_eq_some_if_exists h
  have hp'len := mkProgram_length hp'

  unfold bestProgram
  cases hf : (List.range _).findSome? (_) with
  -- findSome? did not give a program => length p can't be < bc.length due to witness p'
  | none =>
    simp only [Option.getD_none]
    by_contra h
    replace h : p.length < bc.length := by simpa using h
    have := List.findSome?_eq_none_iff.mp hf p.length (by simpa)
    simp [this] at hp'
  -- findSome? found something, this must be smaller/equal to p'
  | some s' =>
    simp only [Option.getD_some]
    -- findSome?_eq_some_iff splits the range into an initial segment where we get "none"
    -- and a first match where we get some
    obtain ⟨ left, firstMatch, right, hRange, hFirstMatch, hLeft ⟩  := List.findSome?_eq_some_iff.mp hf
    -- need to move to range' to get lemmas for n.range = a ++ b
    simp only [List.range_eq_range', List.range'_eq_append_iff, Nat.mul_one, Nat.zero_add] at hRange
    -- clean up the new ∃, show that it just gives first match and clean up all the vars using subst
    obtain ⟨ k, _, hl, hfm ⟩ := hRange
    subst hl
    have := (List.range'_eq_cons_iff.mp hfm.symm).1.symm
    subst this
    -- we also convert the range' back to range
    simp only [←List.range_eq_range'] at hLeft

    have p_ge : p.length ≥ firstMatch := by
      have pLenNotLeft := mt (hLeft p.length) (by simp [hp'])
      have := List.mem_range.not.mp pLenNotLeft
      omega

    have firstMatchLen := mkProgram_length hFirstMatch
    omega

theorem bestProgram_is_CorrectSolution : CorrectSolution bestProgram :=
  ⟨ bestProgram_valid, bestProgram_optimal ⟩

end Correctness
