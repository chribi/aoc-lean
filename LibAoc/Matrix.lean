import Batteries.Data.Fin.Basic
import Mathlib.Data.String.Defs
import Mathlib.Data.Nat.Dist
import Mathlib.Data.FinEnum

@[ext]
structure Mat (h w : Nat) (α : Type) where
  data : Vector α (h * w)
  deriving DecidableEq, Repr, Inhabited

structure Idx (h w : Nat) where
  row : Fin h
  col : Fin w
  deriving DecidableEq, Hashable, Repr, Ord

instance : ToString (Idx h w) where
  toString ij := s!"({ij.row.val}, {ij.col.val})"

inductive Dir where
  | left | up | right | down
  deriving Repr, DecidableEq, Hashable, Inhabited, Ord

def Dir.values : List Dir := [ .left, .up, .right, .down ]
def Dir.toFin (d : Dir) : Fin 4 := ⟨d.ctorIdx, by cases d <;> decide⟩

namespace Idx

theorem flatten_lt (ij : Idx h w) : ij.row * w + ij.col < h * w := by
  calc
    ij.row * w + ij.col < ij.row * w + w := by omega
    _ = (ij.row + 1) * w := by rw [Nat.succ_mul]
    _ ≤ h * w := by
        apply Nat.mul_le_mul_right
        exact Nat.succ_le_of_lt (by omega)

def equivProd : Idx h w ≃ Fin h × Fin w where
  toFun ij := ⟨ij.row, ij.col⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : FinEnum (Idx h w) :=
  FinEnum.ofEquiv _ Idx.equivProd

def toFin (ij : Idx h w) : Fin (h*w) :=
  ⟨ ij.row * w + ij.col, flatten_lt ij⟩

def ofFin (k : Fin (h*w)) : Idx h w :=
  ⟨ Fin.divNat k, Fin.modNat k ⟩

def ofNats? (r c : Nat) : Option (Idx h w) :=
  if hv : r < h ∧ c < w then some ⟨ ⟨r, hv.1⟩, ⟨c, hv.2⟩ ⟩ else none

def ofNats (r c : Nat)
    (hr : r < h := by omega) (hc : c < w := by omega) : Idx h w
  := .mk ⟨r, hr⟩ ⟨c, hc⟩

def ofInts? (r c : Int) : Option (Idx h w) := do
  let r' ← r.toNat?
  let c' ← c.toNat?
  ofNats? r' c'

def delta [Zero α] [One α] (ij : Idx n n) : α :=
  if ij.row = ij.col then 1 else 0

def foldl (h w : Nat) (f : α → Idx h w → α) (init : α) : α :=
  Fin.foldl h (fun a i ↦
    Fin.foldl w (fun b j ↦ f b (Idx.mk i j)) a) init

def foldlM [Monad m] (h w : Nat) (f : α → Idx h w → m α) (init : α) : m α :=
  Fin.foldlM h (fun a i ↦
    Fin.foldlM w (fun b j ↦ f b (Idx.mk i j)) a) init

def forM [Monad m] (h w : Nat) (f : Idx h w → m Unit) : m Unit :=
  foldlM h w (fun _ ij ↦ f ij) ()

def up (ij : Idx h w) : Option (Idx h w) :=
  if ij.row.val > 0 then some ⟨⟨ij.row.val - 1, by omega⟩, ij.col⟩ else none

def down (ij : Idx h w) : Option (Idx h w) :=
  if h : ij.row.val + 1 < h then some ⟨⟨ij.row.val + 1,h⟩, ij.col⟩ else none

def left (ij : Idx h w) : Option (Idx h w) :=
  if ij.col.val > 0 then some ⟨ij.row, ⟨ij.col.val - 1, by omega⟩⟩ else none

def right (ij : Idx h w) : Option (Idx h w) :=
  if h : ij.col.val + 1 < w then some ⟨ij.row, ⟨ij.col.val + 1,h⟩⟩ else none

def move (ij : Idx h w) (d : Dir) : Option (Idx h w) :=
  match d with
  | .left => ij.left
  | .up => ij.up
  | .right => ij.right
  | .down => ij.down

def neighbors (ij : Idx h w) : List (Idx h w) :=
  Dir.values.filterMap ij.move

def dist (ij ij': Idx h w) : Nat :=
  (Nat.dist ij.row ij'.row) + (Nat.dist ij.col ij'.col)

end Idx

-- not available in my lean library version :(
def Vector.modify (v : Vector α n) (i : Fin n) (f : α → α) : Vector α n :=
  ⟨v.toArray.modify i f, by simp⟩

namespace Mat

abbrev height (_ : Mat h w α) : Nat := h
abbrev width (_ : Mat h w α) : Nat := w

-- creation
def ofFn (f : Idx h w → α) : Mat h w α :=
  ⟨Vector.ofFn (f ∘ Idx.ofFin)⟩

def ofFn' (f : Fin h → Fin w → α) : Mat h w α :=
  ofFn fun ij ↦ f ij.row ij.col

def ofRows (rows : Vector (Vector α w) h) : Mat h w α :=
  ofFn' fun i j ↦ rows[i][j]

def map (m : Mat h w α) (f : α → β) : Mat h w β := ⟨m.data.map f⟩

def empty : Mat 0 0 α := .mk ⟨#[], by simp⟩

def const (h w : Nat) (c : α) : Mat h w α
  := .mk (Vector.replicate (h * w) c)

-- access
def get (m : Mat h w α) (ij : Idx h w) : α :=
  m.data[ij.toFin]

def get' (m : Mat h w α) (i : Fin h) (j : Fin w) : α :=
  m.get ⟨i, j⟩

def get? (m : Mat h w α) (r c : Int) : Option α :=
  m.get <$> Idx.ofInts? r c

def getRow (m : Mat h w α) (i : Fin h) : Vector α w :=
  Vector.ofFn fun j ↦ m.get' i j

def getCol (m : Mat h w α) (j : Fin w) : Vector α h :=
  Vector.ofFn fun i ↦ m.get' i j

def find? (m : Mat h w α) (p : α → Bool) : Option α :=
  m.data.find? p

def findIdx? (m : Mat h w α) (p : α → Bool) : Option (Idx h w) :=
  (m.data.findFinIdx? p).map Idx.ofFin

-- modifications
def set (m : Mat h w α) (ij : Idx h w) (x : α) : Mat h w α :=
  ⟨m.data.set ij.toFin x⟩

def set' (m : Mat h w α) (i : Fin h) (j : Fin w) (x : α) : Mat h w α :=
  m.set ⟨i, j⟩ x

def modify (m : Mat h w α) (ij : Idx h w) (f : α → α) : Mat h w α :=
  ⟨m.data.modify ij.toFin f⟩

def modify' (m : Mat h w α) (i : Fin h) (j : Fin w) (f : α → α) : Mat h w α :=
  m.modify ⟨i, j⟩ f

def swap (m : Mat h w α) (ij ij' : Idx h w) : Mat h w α :=
  ⟨m.data.swap ij.toFin ij'.toFin⟩

instance : GetElem (Mat h w α) (Idx h w) α (fun _ _ ↦ True) where
  getElem m ij _ := m.get ij

def subMat (m : Mat h w α) (r0 c0 h' w': Nat) (hh : r0 + h' ≤ h) (hw : c0 + w' ≤ w) : Mat h' w' α :=
  .ofFn' fun i j ↦ m.get' ⟨r0 + i.val, by omega⟩ ⟨c0 + j.val, by omega⟩

-- Algebra
-- use vector instances where possible
def add [Add α] (a : Mat n m α) (b : Mat n m α) := Mat.mk <| a.data + b.data
def sub [Sub α] (a : Mat n m α) (b : Mat n m α) := Mat.mk <| a.data - b.data
def smul [SMul α β] (s : α) (a : Mat n m β)  := Mat.mk <| s • a.data
def neg [Neg α] (a : Mat n m α)  := Mat.mk <| -a.data
def zero [Zero α] : Mat n m α := Mat.mk 0
def one [Zero α] [One α] : Mat n n α := ofFn Idx.delta

instance [Add α] : Add (Mat n m α) := ⟨add⟩
instance [Sub α] : Sub (Mat n m α) := ⟨sub⟩
instance [SMul α β] : SMul α (Mat n m β) := ⟨smul⟩
instance [Neg α] : Neg (Mat n m α) := ⟨neg⟩
instance [Zero α] : Zero (Mat n m α) := ⟨zero⟩
instance [Zero α] [One α] : One (Mat n n α) := ⟨one⟩

section Mult
variable [Add α] [Mul α] [Zero α]

def finSum (n : Nat) (f : Fin n → α) : α :=
  Fin.foldl n (fun acc i ↦ acc + f i) 0

def mul (a : Mat n m α) (b : Mat m l α) : Mat n l α :=
  ofFn' fun i k ↦ finSum m (fun j ↦ a[Idx.mk i j] * b[Idx.mk j k])

def mulVec (a : Mat n m α) (v : Vector α m) : Vector α n :=
  Vector.ofFn fun i ↦ finSum m fun j ↦ a[Idx.mk i j] * v[j]

def vecMul (v : Vector α n) (a : Mat n m α) : Vector α m :=
  Vector.ofFn fun j ↦ finSum n fun i ↦ v[i] * a[Idx.mk i j]

instance : HMul (Mat n m α) (Mat m l α) (Mat n l α) := ⟨mul⟩
instance : HMul (Mat n m α) (Vector α m) (Vector α n) := ⟨mulVec⟩
instance : HMul (Vector α n) (Mat n m α)  (Vector α m) := ⟨vecMul⟩
instance : Mul (Mat n n α) := ⟨mul⟩

end Mult

-- Gauss-Jordan elimination: Write a single function for all forms, i.e matrix A, augmented [A|B], [A|v]
class RowOps (α : Type) (n : Nat) (τ : Type) where
  swap : Fin n → Fin n → τ → τ
  scale : Fin n → α → τ → τ
  addMul : Fin n → Fin n → α → τ → τ

instance [Add α] [Mul α] : RowOps α n (Mat n m α) where
  swap i i' a := Fin.foldl m (fun a' j ↦ a'.swap ⟨i, j⟩ ⟨i', j⟩) a
  scale i s a := Fin.foldl m (fun a' j ↦ a'.modify ⟨i, j⟩ (s * ·)) a
  addMul i i' s a := Fin.foldl m (fun a' j ↦
      let xi := a'[(⟨i, j ⟩ : Idx n m)]
      let xi' :=  a'[(⟨i', j⟩ : Idx n m)]
      a'.set ⟨i, j⟩ (xi + s * xi')) a

instance [Add α] [Mul α] : RowOps α n (Vector α n) where
  swap i i' v := v.swap i i'
  scale i s v := v.modify i (s * ·)
  addMul i i' s v :=
     let xi := v[i]
     let xi' := v[i']
     v.set i (xi + s * xi')

instance [Add α] [Mul α] : RowOps α n Unit where
  swap _ _ _ := Unit.unit
  scale _ _ _ := Unit.unit
  addMul _ _ _ _ := Unit.unit

-- result type for Gauss-Jordan elimination of [A|B] with B : τ
structure ElimResult (h w : Nat) (α τ : Type) where
  rref : Mat h w α -- reduced row echolon form
  rhs : τ
  pivots : Vector (Option (Fin h)) w -- pivot of each column

section Elim

-- maybe future: Make more generic so it can work on floats, would need other pivot and ==0? strategy
variable {h w : Nat}
variable [Add α] [Mul α] [Neg α] [Inv α] [Zero α] [One α] [DecidableEq α]
variable [RowOps α h τ]

private def findPivot (r : Fin h) (a : Mat h w α) (col : Fin w) : Option (Fin h) :=
  Fin.find? fun i ↦ r ≤ i ∧ a.get ⟨i, col⟩ ≠ 0

def gaussJordan (A : Mat h w α) (B : τ) : ElimResult h w α τ := Id.run do
  let mut A := A
  let mut B := B
  let mut r := 0
  let mut pivots : Vector (Option (Fin h)) w := Vector.replicate w none
  for col in List.finRange w do
    if hr : r < h then
      let r' : Fin h := ⟨ r, by omega ⟩
      match findPivot r' A col with
      | none => continue
      | some row =>
        if r' ≠ row then
          A := RowOps.swap (α:=α) r' row A
          B := RowOps.swap (α:=α) r' row B

        let f := (A.get ⟨r', col⟩)⁻¹
        if f ≠ 1 then
          A := RowOps.scale r' f A
          B := RowOps.scale r' f B

        for i in List.finRange h do
          if i = r' then continue
          let f := A.get ⟨i, col⟩
          if f = 0 then continue
          A := RowOps.addMul i r' (-f) A
          B := RowOps.addMul i r' (-f) B

        pivots := pivots.set col r'
        r := r + 1
    else
      break
  return ElimResult.mk A B pivots

private def rank (r : ElimResult h w α τ) : Nat :=
  r.pivots.countP (·.isSome)

def invert? (A : Mat n n α) : Option (Mat n n α) :=
  let gjResult := gaussJordan A (1 : Mat n n α)
  if rank gjResult = n then
    some gjResult.rhs
  else
    none

-- solve Ax=b and return a solution if one exists (note: will select a solution if multiple exist)
def solve? (A : Mat h w α) (b : Vector α h) : Option (Vector α w) :=
  let result := gaussJordan A b
  let rank := rank result
  let valid := List.finRange h |>.all fun i ↦ i < rank ∨ result.rhs[i] = 0
  if valid then
    some <| Vector.ofFn fun j ↦ match result.pivots[j] with
      | some i => result.rhs[i]
      | none   => 0
  else
    none

end Elim

-- formatting
def format [ToString α] (m : Mat h w α) (width : Nat := 1) (sep : String := " "): String :=
  let formatRow : Fin h → String := fun i ↦
    String.intercalate sep <| (List.finRange w).map (fun j ↦ (toString (m.get' i j)).leftpad width)

  String.intercalate "\n" <| (List.finRange h).map formatRow

instance [ToString α] : ToString (Mat h w α) where
  toString := format

instance (priority := high) : ToString (Mat h w Char) where
  toString m := format (sep := "") m

end Mat

-- useful as output type
structure AnyMat α where
  height : Nat
  width : Nat
  matrix : Mat height width α
  deriving Repr

instance : Inhabited (AnyMat α) := ⟨⟨0, 0, Mat.empty ⟩⟩

instance : CoeOut (Mat h w α) (AnyMat α) where
  coe m := ⟨h, w, m⟩
