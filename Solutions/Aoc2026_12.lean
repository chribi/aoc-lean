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

-- NOTE: The input is **very** friendly:
--  - each rec0-room only has connections in the middle
--  - the sides that are connected by the rec0-room are the same as connected by the mundane room
-- => A path in the rec0-room will work in the rec[n] room
-- ==> We just need to calculate the paths in the rec[0] room, and can then use it to update costs
--     for all the rec[n] rooms

def allRooms (input : InputData) (f : Room input.size → α) : Std.HashMap Char α :=
  input.rooms.foldl (fun res room ↦ res.insert room.name (f room)) {}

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

def mundaneRoomConnections (sizePos : size > 0) (room : Room size) : List (Dir × Dir × Nat) :=
  dirPairs.filterMap (fun dp ↦ (dp.1, dp.2, ·) <$>
      Graph.aStarDistMap room.mundaneMap (getDoorway sizePos dp.1) (getDoorway sizePos dp.2))

def allMundaneConnections (input : InputData) : Std.HashMap Char (List (Dir × Dir × Nat)) :=
  allRooms input (mundaneRoomConnections input.sizePos)

-- because input is nice, any connection through a room is given by the sides
-- (as all connections start/end in the middle of a sice
structure Conn where
  room : Char
  e0 : Dir
  e1 : Dir
  deriving DecidableEq, Hashable, Repr

abbrev ConnCosts := Std.HashMap Conn Nat

def toConnCosts (connections : Std.HashMap Char (List (Dir × Dir × Nat))) : ConnCosts :=
  connections.toList.foldl (fun costs (r, cxns) ↦
    cxns.foldl (fun c (e0, e1, cost) ↦
      c.insert ⟨r, e0, e1⟩ cost) costs) {}

abbrev RecGraph α [BEq α] [Hashable α] := Std.HashMap α (List (α × Conn))

def RecGraph.insertCons [BEq α] [Hashable α] (g : RecGraph α) (key : α) (val : α × Conn) :
    RecGraph α :=
  g.alter key (fun vs ↦ some (val :: (vs.getD [])))

def RecGraph.addCxn (g : RecGraph (GridEdge n n)) (ij : Idx n n) (cxn : Conn) : RecGraph (GridEdge n n) :=
  g |>.insertCons (ij.moveEdge cxn.e0) (ij.moveEdge cxn.e1, cxn)
    |>.insertCons (ij.moveEdge cxn.e1) (ij.moveEdge cxn.e0, cxn)

def recModeEdgeGraph (input : InputData)
    (roomConnections : Std.HashMap Char (List (Dir × Dir × Nat)))
    (room : Room input.size) :
    RecGraph (GridEdge input.size input.size) :=
  Idx.foldl (init := {}) input.size input.size fun g ij ↦
    let recRoom := room.recMap[ij]
    let cxns := roomConnections.getD recRoom []
    cxns.foldl (fun g' cxn ↦ RecGraph.addCxn g' ij ⟨recRoom, cxn.1, cxn.2.1⟩) g

def recModeEdgeGraphs (input : InputData) (roomConnections : Std.HashMap Char (List (Dir × Dir × Nat))) :
    Std.HashMap Char (RecGraph (GridEdge input.size input.size)) :=
  allRooms input (recModeEdgeGraph input roomConnections)

def recGraphNeighbors [BEq α] [Hashable α] (g : RecGraph α) (costs : ConnCosts) (x : α) : List (α × Nat) :=
  (g.getD x []).map (fun c ↦ (c.1, 1 + costs.getD c.2 0)) -- stupid off-by-1, we need an extra step to "enter" the room

def getConnCost? (nPos : n > 0) (conn : Conn) (costs : ConnCosts)
    (recGraphs : Std.HashMap Char (RecGraph (GridEdge n n))) : Option Nat := do
  let roomGraph ← recGraphs.get? conn.room
  let e0 := (getDoorway nPos conn.e0).moveEdge conn.e0
  let e1 := (getDoorway nPos conn.e1).moveEdge conn.e1
  Graph.aStarDist (recGraphNeighbors roomGraph costs) (fun _ ↦ 0) e0 e1

def levelUp (nPos : n > 0) (recGraphs : Std.HashMap Char (RecGraph (GridEdge n n))) (currentCosts : ConnCosts) : ConnCosts :=
  currentCosts.keys.foldl (fun nextCosts conn ↦
    let c := getConnCost? nPos conn currentCosts recGraphs
    match c with
    | some cost => nextCosts.insert conn (cost - 1) -- stupid off-by-1 in the other direction
    | none => nextCosts) {}

def part1 (input : InputData) : IO Unit := do
  IO.println "Mundane connections ..."
  let mundane := allMundaneConnections input
  IO.println "RecMode Graphs ..."
  let recGraphs := recModeEdgeGraphs input mundane
  let mut costs := toConnCosts mundane
  let tlr' := costs.getD (⟨'T', .left, .right⟩) 1337
  IO.println s!"Cost 'T' Left -> Right: {tlr'}"
  for lvl in [0:10] do
    IO.println s!"Costs Lvl {lvl} ..."
    costs := levelUp input.sizePos recGraphs costs
    let tlr := costs.getD (⟨'T', .left, .right⟩) 1337
    IO.println s!"Cost 'T' Left -> Right: {tlr}"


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
def main := LibAoc.Cli.aocMainIO' prepare part1
