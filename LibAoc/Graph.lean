import Std.Data.HashMap
import Batteries.Data.BinaryHeap
import Batteries.Data.BinaryHeap.Basic
import Mathlib.Data.Fintype.Card
import LibAoc.Matrix

open Batteries (BinaryHeap)

namespace Graph

structure UnvisitedNode α where
  node : α
  cost : Nat

-- inverse order, as BinaryHeap is max heap
instance {α : Type _} : Ord (UnvisitedNode α) where
  compare a b := Ord.compare b.cost a.cost

def extractMaxValid [Ord α] (heap : BinaryHeap α) (isValid : α → Bool) : Option α × BinaryHeap α :=
  match _hMatch : heap.extractMax with
  | (none, heap') => (none, heap')
  | (some elt, heap') => if isValid elt then (some elt, heap') else extractMaxValid heap' isValid
  termination_by heap.size
  decreasing_by
    unfold BinaryHeap.extractMax at _hMatch
    injection _hMatch with hMax hPop
    have : 0 < heap.size := BinaryHeap.size_pos_of_max hMax
    rw [←hPop, BinaryHeap.size_popMax]
    omega

-- note: needs consistent heuristic
def aStarDistBounded [BEq α] [Hashable α] (neighbors : α → List (α × Nat))
    (h : α → Nat) (start goal : α) (nodeCount : Nat) : Option Nat := Id.run do
  let mut openNodes := BinaryHeap.singleton (UnvisitedNode.mk start (h start))
  let mut dist : Std.HashMap α Nat := singleton (start, 0)
  for _ in [0:nodeCount] do
    match extractMaxValid openNodes (fun uv ↦ dist.getD uv.node 0 + h uv.node ≥ uv.cost) with
    | (none, _) => return none
    | (some current, openNodes') =>
      openNodes := openNodes'
      let curDist := dist.getD current.node 0 -- this must always be present

      if current.node == goal then return some curDist

      for (nb, edgeCost) in neighbors (current.node) do
        let distViaCur := curDist + edgeCost
        if (dist.get? nb).all (distViaCur < ·) then
          dist := dist.insert nb distViaCur
          let estimate := distViaCur + h nb
          openNodes := openNodes.insert (UnvisitedNode.mk nb estimate)
  return none

def aStarDist [Fintype α] [BEq α] [Hashable α] (neighbors : α → List (α × Nat))
    (h : α → Nat) (start goal : α) : Option Nat :=
  aStarDistBounded neighbors h start goal (Fintype.card α)

-- for unlimited graphs we need an explicit maxCount of nodes to explore
def distancesBounded [BEq α] [Hashable α] (neighbors : α → List (α × Nat))
    (start : α) (maxCount : Nat) : Std.HashMap α Nat := Id.run do
  let mut openNodes := BinaryHeap.singleton (UnvisitedNode.mk start 0)
  let mut dist : Std.HashMap α Nat := singleton (start, 0)
  for _ in [0:maxCount] do
    match extractMaxValid openNodes (fun uv ↦ uv.cost = dist.getD uv.node 0) with
    | (none, _) => return dist
    | (some current, openNodes') =>
      openNodes := openNodes'
      for (nb, edgeCost) in neighbors (current.node) do
        let distViaCur := current.cost + edgeCost
        if (dist.get? nb).all (distViaCur < ·) then
          dist := dist.insert nb distViaCur
          openNodes := openNodes.insert (UnvisitedNode.mk nb distViaCur)
  dist

-- For Fintype we can explore everything
def distances [Fintype α] [BEq α] [Hashable α] (neighbors : α → List (α × Nat)) (start : α) : Std.HashMap α Nat :=
  distancesBounded neighbors start (Fintype.card α)

-- helpers for typical AoC maps where '#' is a wall
private def mapNeighbors (map : Mat h w Char) (ij : Idx h w) : List (Idx h w × Nat) :=
  ij.neighbors.filter (fun nb ↦ map[nb] ≠ '#') |>.map (fun nb ↦ (nb, 1))

def aStarDistMap (map : Mat h w Char) (start goal : Idx h w) : Option Nat :=
  aStarDist (mapNeighbors  map) (Idx.dist goal) start goal

def distancesMap (map : Mat h w Char) (start : Idx h w) : Std.HashMap (Idx h w) Nat :=
  distances (mapNeighbors map) start

end Graph
