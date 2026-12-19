import LibAoc.Matrix

-- For a Grid/Matrix h×w we can get the boundaries between grid cells
inductive GridEdge h w where
  | hEdge (row : Fin (h + 1)) (col : Fin w)
  | vEdge (row : Fin h) (col : Fin (w+1))
  deriving Repr, DecidableEq, Hashable, Ord

namespace GridEdge

def isInner (edge : GridEdge h w) : Bool :=
  match edge with
  | .hEdge row _ => row.val > 0 && row.val < h
  | .vEdge _ col => col.val > 0 && col.val < w

def isOuter (edge : GridEdge h w) : Bool := !edge.isInner

def equivSumProd : GridEdge h w ≃ (Fin (h + 1) × Fin w) ⊕ (Fin h × Fin (w + 1)) where
  toFun e := match e with
    | .hEdge r c => .inl ⟨r, c⟩
    | .vEdge r c => .inr ⟨r, c⟩
  invFun p := match p with
    | .inl f => .hEdge f.1 f.2
    | .inr f => .vEdge f.1 f.2
  left_inv edge := by cases edge <;> rfl
  right_inv sum := by cases sum <;> rfl

instance : FinEnum (GridEdge h w) := FinEnum.ofEquiv  _ equivSumProd

end GridEdge

namespace Idx

def upEdge (ij : Idx h w) : GridEdge h w :=
  .hEdge ij.row.castSucc ij.col

def downEdge (ij : Idx h w) : GridEdge h w :=
  .hEdge ij.row.succ ij.col

def leftEdge (ij : Idx h w) : GridEdge h w :=
  .vEdge ij.row ij.col.castSucc

def rightEdge (ij : Idx h w) : GridEdge h w :=
  .vEdge ij.row ij.col.succ

def moveEdge (ij : Idx h w) (d : Dir) : GridEdge h w :=
  match d with
  | .left => ij.leftEdge
  | .up => ij.upEdge
  | .right => ij.rightEdge
  | .down => ij.downEdge

end Idx

