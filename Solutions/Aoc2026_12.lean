import LibAoc.Cli
import LibAoc.Parse
import LibAoc.Matrix
import LibAoc.Graph
import LibAoc.GridEdge

import Mathlib.Data.Nat.Basic

open LibAoc.Parse


structure Room size where
  name : Char
  recMap : Mat size size Char
  mundaneMap : Mat size size Char
  deriving Repr

structure InputData where
  size : Nat
  rooms : List (Room size)
  sizePos : size > 0
  deriving Repr

section Parsing -- :(((((

def readMatWithSize (h w : Nat) (lines : Array String) : Option (Mat h w Char) := do
  let ⟨ h', w', m ⟩ := asMatrix lines
  if hh : h' = h ∧ w' = w then
    some (hh.1 ▸ hh.2 ▸ m)
  else none

def readName (s : String) : Option Char :=
  match s.toList with
  | ['R', 'o', 'o', 'm', ' ', '"', c, '"', ':'] => some c
  | _ => none

def readRoomWithSize (size : Nat) (nameLs recMapLs mundMapLs : Array String) : Option (Room size) := do
  let name ← readName (asSingleLine nameLs)
  let recMap ← readMatWithSize size size recMapLs
  let mundMap ← readMatWithSize size size mundMapLs
  return .mk name recMap mundMap

def readRoomWithSize' (size : Nat) (chunk : List (Array String)) : Option (Room size) :=
  match chunk with
  | [nameLs, recMapLs, mundMapLs] => readRoomWithSize size nameLs recMapLs mundMapLs
  | _ => none

def readRoomsWithSize (size : Nat) (blocks : List (Array String)) : Option (List (Room size)) :=
  blocks.toChunks 3 |>.mapM (readRoomWithSize' size)

def readRooms (input : List (Array String)) : Option InputData :=
  match input with
  | _::rm::_ =>
      let ⟨ size, _, _ ⟩ := asMatrix rm
      if sizePos : size > 0 then
        (readRoomsWithSize size input).map (.mk size · sizePos)
      else none
  | _ => none

def prepare (inputLines : Array String) : Option InputData :=
  splitAtEmptyLines  inputLines |>.filter (! ·.isEmpty) |>.toList |> readRooms

end Parsing

-- "unordered" pairs
def dirPairs : List (Dir × Dir) :=
  Dir.values.product Dir.values |>.filter (fun (d1, d2) ↦ compare d1 d2 == .lt)

def getDoorway {size : Nat} (sizePos : size > 0) (d : Dir) : Idx size size :=
  let mid : Fin size := ⟨ size / 2, by omega ⟩
  let zero : Fin size := ⟨ 0, by omega ⟩
  let max : Fin size := ⟨ size - 1, by omega ⟩
  match d with
  | .left => ⟨ mid, zero ⟩
  | .up => ⟨ zero, mid ⟩
  | .right => ⟨ mid, max ⟩
  | .down => ⟨ max, mid ⟩

def mundaneConnections (sizePos : size > 0) (room : Room size) : List (Dir × Dir × Nat) :=
  dirPairs.filterMap (fun dp ↦ (dp.1, dp.2, ·) <$>
      Graph.aStarDistMap room.mundaneMap (getDoorway sizePos dp.1) (getDoorway sizePos dp.2))

def allMundaneConnections (input : InputData) : Std.HashMap Char (List (Dir × Dir × Nat)) :=
  input.rooms.foldl (init := {}) (fun res room ↦
    res.insert room.name (mundaneConnections input.sizePos room))

abbrev AdjGraph α [BEq α] [Hashable α] := Std.HashMap α (List (α × Nat))

def AdjGraph.insertCons (g : AdjGraph (GridEdge n n)) (key : GridEdge n n) (val : GridEdge n n × Nat) :
    AdjGraph (GridEdge n n) :=
  g.alter key (fun vs ↦ some (val :: (vs.getD [])))

def AdjGraph.addCxn (g : AdjGraph (GridEdge n n)) (ij : Idx n n) (cxn : Dir × Dir × Nat) : AdjGraph (GridEdge n n) :=
  let ⟨ e0, e1, cost ⟩ := cxn
  g |>.insertCons (ij.moveEdge e0) (ij.moveEdge e1, cost)
    |>.insertCons (ij.moveEdge e1) (ij.moveEdge e0, cost)

def recModeEdgeGraph (input : InputData)
    (lastLevelConnections : Std.HashMap Char (List (Dir × Dir × Nat)))
    (room : Room input.size) :
    AdjGraph (GridEdge input.size input.size) :=
  Idx.foldl (init := {}) input.size input.size fun g ij ↦
    let recRoom := room.recMap[ij]
    let cxns := lastLevelConnections.getD recRoom []
    cxns.foldl (fun g' cxn ↦ AdjGraph.addCxn g' ij cxn) g

def boundaryEdges (n : Nat) : List (GridEdge n n) := FinEnum.toList (GridEdge n n) |>.filter GridEdge.isOuter

def boundaryConnections (g : AdjGraph (GridEdge n n)) : List (GridEdge n n × GridEdge n n × Nat) :=
  let bnds := boundaryEdges n
  bnds.flatMap fun e ↦
    let dists := Graph.distances (fun e' ↦ g.getD e' []) e
    bnds.filter (fun e' ↦ compare e e' = .lt)
      |>.filterMap (fun e' ↦ (e, e', ·) <$> dists.get? e')


def prettifyEdge (e : GridEdge n n) : String :=
  match e with
  | .vEdge r c => if c.val = 0 then s!"lft {r.val}" else s!"rgt {r.val}"
  | .hEdge r c => if r.val = 0 then s!"up  {c.val}" else s!"dwn {c.val}"

def prettifyCxn0 (cxn : Dir × Dir × Nat) : String :=
  s!"{repr cxn.1} --> {repr cxn.2.1} : COST {cxn.2.2}"

def prettifyCxn (cxn : GridEdge a a × GridEdge a a × Nat) : String :=
  s!"{prettifyEdge cxn.1} --> {prettifyEdge cxn.2.1} : COST {cxn.2.2}"

def prettifyCxns (cxns : List (GridEdge a a × GridEdge a a × Nat)) : String :=
  String.intercalate "\n" (cxns.map prettifyCxn)

def prettifyCxns0 (cxns : List (Dir × Dir × Nat)) :=
  String.intercalate "\n" (cxns.map prettifyCxn0)

def debugR0Connections (input : InputData) :=
  let mundCxns := allMundaneConnections input
  input.rooms.forM (fun room ↦ do
    let g := recModeEdgeGraph input mundCxns room
    let rcxns := boundaryConnections g
    let mcxns := mundCxns.getD room.name []
    IO.println s!"Room {room.name} {rcxns.length} {mcxns.length}"
    IO.println s!"Mundance cxns:\n{prettifyCxns0 mcxns}\n"
    IO.println s!"R0 cxns:\n{prettifyCxns rcxns}\n")

-- NOTE: The input is **very** friendly:
--  - each rec0-room only has connections in the middle
--  - the sides that are connected by the rec0-room are the same as connected by the mundane room
-- => A path in the rec0-room will work in the rec[n] room
-- ==> We just need to calculate the paths in the rec[0] room, and can then use it to update costs
--     for all the rec[n] rooms

def part1 (input : InputData) : Int := 0
def part2 (input : InputData) : Int := 0


def sampleInput := #[
  "Room \"T\":", "", "92tt9", "2929t", "TTt2T", "ttt29", "99t9t", "", "##.##", "##..#", "..#..", "#...#", "##.##",
  "", "",
  "Room \"t\":", "", "t9tt9", "9t2tt", "t9t9t", "tt22t", "9tt29", "", "##.##", "##..#", "..#..", "#..##", "##.##",
  "", "",
  "Room \"9\":", "", "92229", "ttt9t", "t2ttt", "t9t29", "9tt9t", "", "##.##", "###.#", "..#..", "#.###", "##.##",
  "", "",
  "Room \"2\":", "", "92299", "222t2", "222t2", "9t222", "29229", "", "##.##", "#..##", "..#..", "##..#", "##.##",
]

-- #eval prepare sampleInput
-- #eval (prepare sampleInput).mapM debugMundaneConnections
-- #eval (prepare sampleInput).mapM debugR0Connections

--def main : List String → IO UInt32 := LibAoc.Cli.aocMain' prepare part1 part2
def main := LibAoc.Cli.aocMainIO' prepare debugR0Connections
