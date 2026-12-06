module

public import Mathlib.Data.FinEnum

@[expose] public section

structure Map2d (α : Type) where
  height : Nat
  width : Nat
  rows : Vector (Vector α width) height

structure Pos2d (height width : Nat) where
  row : Fin height
  col : Fin width
  deriving DecidableEq, Repr, Hashable

abbrev Map2d.Pos (m : Map2d α) : Type := Pos2d m.height m.width

def Map2d.get (m : Map2d α) (i : Fin m.height) (j : Fin m.width) : α := m.rows[i][j]
def Map2d.getP (m : Map2d α) (p : m.Pos) : α := m.rows[p.row][p.col]

instance : GetElem (Map2d α) (Nat × Nat) α (fun m p ↦ p.1 < m.height ∧ p.2 < m.width) where
  getElem m p h := m.get ⟨p.1, h.1⟩ ⟨p.2, h.2⟩

syntax:max term noWs "[" term "," term "]" : term
macro_rules
  | `($m[ $i, $j ]) => `(Map2d.get $m $i $j)

def Map2d.ofArrayArray (rows : Array (Array α)) : Map2d α :=
  let h := rows.size
  let w := (rows.map (Array.size)).min?.getD 0
  let le_w : ∀ r ∈ rows, w ≤ r.size  := fun r hr ↦ by
    simp only [w]
    cases hmin? : (rows.map Array.size).min? with
    | none => simp
    | some w' =>
      simp only [Option.getD_some]
      rw [Array.min?_eq_some_iff] at hmin?
      have hm : r.size ∈ (rows.map Array.size) := Array.mem_map_of_mem hr
      exact hmin?.2 _ hm
  let mkRow : { x // x ∈ rows } → Vector α w := fun ⟨ r, hr ⟩ ↦ Vector.ofFn fun j ↦ r[j]'(by exact trans j.isLt (le_w r hr))
  let rows' : Array (Vector α w) := rows.attach.map mkRow
  let h := rows'.size
  ⟨ h, w, ⟨ rows', rfl ⟩ ⟩

def Map2d.ofStrings (input : Array String) := ofArrayArray (input.map fun s ↦ s.chars.toArray)

def Pos2d.equivProd : Pos2d h w ≃ Fin h × Fin w where
  toFun p := ⟨ p.row, p.col ⟩
  invFun p := ⟨ p.1, p.2 ⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Pos2d.of (r c : Nat) (hr : r < h := by omega) (hc : c < w := by omega) : Pos2d h w := ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
def Pos2d.of? (r c : Nat) : Option (Pos2d h w) :=
  if q : r < h ∧ c < w then some ⟨⟨r, q.1⟩, ⟨c, q.2⟩⟩ else none

def Pos2d.ofInts? (r c : Int) : Option (Pos2d h w) := do
  let (r' : Nat) ← r.toNat?
  let (c' : Nat) ← c.toNat?
  Pos2d.of? r' c'

instance : FinEnum (Pos2d h w) := FinEnum.ofEquiv _ Pos2d.equivProd

instance : ToString (Pos2d h w) where
  toString p := s!"({p.row}, {p.col})"

instance : ToString (Map2d Char) where
  toString m := String.intercalate "\n" <| m.rows.toList.map (fun row ↦ String.ofList row.toList)

instance : ToString (Map2d Nat) where
  toString m := String.intercalate "\n" <| m.rows.toList.map
    (fun row ↦ String.intercalate " " (row.toList.map toString))

end
