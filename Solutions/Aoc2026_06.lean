import LibAoc.Cli
import LibAoc.Parse
import LibAoc.Map2d

import Mathlib.Data.List.MinMax

open LibAoc.Parse

abbrev InputData := Array (Nat × List Nat)

def readLine (s : String) : Option (Nat × List Nat) := do
  let nums := getNats s
  return (← nums.head?, nums.tail)

def prepare (inputLines : Array String) : InputData := inputLines.filterMap readLine

abbrev AdjGraph := Std.HashMap Nat (List Nat)

def insertOrAdd (e : Nat) (adj : Option (List Nat)) : Option (List Nat)
:= some ((adj.getD []).cons e).dedup

def addConnection (g : AdjGraph) (a b : Nat) :=
  g.alter a (insertOrAdd b)

def addConnectionsSym (g : AdjGraph) (cxns : Nat × List Nat) : AdjGraph := Id.run do
  let mut g := g
  for b in cxns.2 do
    g := addConnection g cxns.1 b
    g := addConnection g b cxns.1
  return g

def toAdjGraph (cxns : InputData) : AdjGraph :=
  cxns.foldl addConnectionsSym {}

-- helper to check that given input graph has all edges specified
def adjHisto (g : AdjGraph) : List (Nat × Nat) :=
  let adjCounts := g.values.map List.length
  adjCounts.dedup.map (fun c ↦ (c, adjCounts.count c))

-- should be in Init.Data.Vector.Basic, probably need to update libs
def Vector.modify (xs : Vector α n) (i : Nat) (f : α → α) : Vector α n :=
  ⟨ xs.toArray.modify i f, by simp ⟩

-- NOTE: working with 2d arrays/vectors is a bit annoying
def set2 (m : Vector (Vector α n) n) (i j : Fin n) (x : α) : Vector (Vector α n) n :=
  m.modify i (·.set j x)

def HashMap.find [BEq α] [Hashable α] (m : Std.HashMap α β) (p : α → β → Bool) : Option α := Id.run do
  for x in m do
    if p x.1 x.2 then return some x.1
  return none

-- try to get Fin values by calculating in Nat and then converting down via omega
macro "⟪" e:term "⟫" : term => `(⟨($e : Nat), by omega⟩)

def intersect : Option (List Nat) → Option (List Nat) → Option (List Nat)
  | some a, some b => some (a ∩ b)
  | some a, none   => some a
  | none  , some b => some b
  | none  , none   => none

def getCandidates (m : Vector (Vector Nat size) size) (g : AdjGraph) (i j : Fin size) : Option (List Nat) := do
  let nb1 := if h : i.val > 0 then some <| m.get ⟪i - 1⟫ |>.get j else none
  let nb2 := if h : j.val > 0 then some <| m.get i |>.get ⟪j-1⟫ else none
  -- candidates have to be adjacent to both up and left element (if existing)
  let nb1nbs := nb1.bind g.get?
  let nb2nbs := nb2.bind g.get?
  intersect nb1nbs nb2nbs

def unusedNeighbors (n : Nat) (g : AdjGraph) (used : Std.HashSet Nat) : Nat :=
  let nbs := g.getD n []
  nbs.countP (fun k ↦ !used.contains k)

def selectCandidate (candidates : List Nat) (g : AdjGraph) (used : Std.HashSet Nat) : Option Nat :=
  candidates
    |>.filter (fun c ↦ !used.contains c)
    |>.argmin (fun c ↦ unusedNeighbors c g used)

def findNext (m :Vector (Vector Nat size) size) (g : AdjGraph) (used : Std.HashSet Nat) (i j : Fin size) : Option Nat := do
  let cs ← getCandidates m g i j
  selectCandidate cs g used

def buildMap (g : AdjGraph) : Option (Map2d Nat) := do
  let size := Nat.sqrt g.size
  guard (size * size = g.size)
  let mut used : Std.HashSet Nat := {}
  let mut m : Vector (Vector Nat size) size
    := Vector.replicate size (Vector.replicate size 0)
  for i in List.finRange size do
    for j in List.finRange size do
      let mut elt := 0
      if i.toNat = 0 ∧ j.toNat = 0 then
        elt := (← HashMap.find g fun _ b ↦ b.length == 2)
      else
        elt := (← findNext m g used i j)
      m := set2 m i j elt
      used := used.insert elt
  return ⟨ size, size, m ⟩

def prepareMap := buildMap ∘ toAdjGraph ∘ prepare

def input := IO.FS.lines "input/2026-06.txt"
set_option pp.rawOnError true
#eval adjHisto <$> toAdjGraph <$> prepare <$> input

def sampleInput := #["7-8", "6-9,8", "1-4,6", "5-7,6,2", "9-2,4", "3-1", "8-3"]
#eval adjHisto <| toAdjGraph  <| prepare sampleInput
#eval buildMap (toAdjGraph <| prepare sampleInput)

def part1' (m : Map2d Nat) : Nat :=
  let c := m.width / 2
  if h : c < m.width ∧ c < m.height then -- always true for valid inputs, but lean wants proof ...
    m.get ⟪c⟫ ⟪c⟫
  else 0

#guard part1' <$> prepareMap  sampleInput = some 6

-- calculate via Int to avoid nasty 0-truncation errors like last time ...
def find (n : Nat) (m : Map2d Nat) : Option (Int × Int) :=
  FinEnum.toList (m.Pos)
    |>.find? (fun p ↦ m.getP p = n)
    |>.map (fun p ↦ ⟨ p.row.val, p.col.val ⟩)

def mirror (p : Int × Int) := (-p.1, p.2)
def rot (p : Int × Int) := (-p.2, p.1)
-- only 8 symmetries, just brute force it ...
def symmetries : List (Int × Int → Int × Int) :=
  [ id, rot, rot^2, rot^3, mirror, mirror ∘ rot, mirror ∘ rot^2, mirror ∘ rot^3]

def part2' (m : Map2d Nat) : Option (Int × Int) := do
  let mut a1 ← find 1 m
  let mut a2 ← find 2 m
  let mut a3 ← find 3 m
  let mut x ← find 2026 m
  let a1' : (Int × Int) := (47, 30)
  let a2' : (Int × Int) := (29,59)
  let a3' : (Int × Int) := (56,35)
  -- move everything so a1 is at (0,0)
  a2 := a2 - a1
  a3 := a3 - a1
  x := x - a1
  let a12' := a2' - a1'
  let a13' := a3' - a1'
  let sym ← symmetries.find? (fun sym ↦ sym a2 = a12' ∧ sym a3 = a13')
  return a1' + sym x


def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepareMap (Functor.map part1') (Option.map part2')

