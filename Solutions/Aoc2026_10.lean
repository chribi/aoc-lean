import LibAoc.Cli
import LibAoc.Parse
import LibAoc.Matrix
import LibAoc.Graph

open LibAoc.Parse

abbrev Maze := AnyMat Char
abbrev Region := List Maze
abbrev InputData := List Region

def readRegion (input : Array String) : Region :=
  let ⟨h, w, m⟩ := input |> asMatrix
  let bounds := List.finRange w |>.filter (fun j ↦ (m.getCol j).all (· = '#'))
  List.zipWith (fun (j j' : Fin w) ↦ m.subMat 0 j h (j' - j) (by omega) (by omega))
    bounds (bounds.tail)

def prepare (inputLines : Array String) : InputData :=
  inputLines |> splitAtEmptyLines |>.toList |>.map readRegion

def neighbors (maze : Mat h w Char) (ij : Idx h w) : List (Idx h w × Nat) :=
  ij.neighbors.filter (fun nb ↦ maze[nb] ≠ '#') |>.map (fun nb ↦ (nb, 1))

def findStart (maze : Mat h w Char) : Option (Idx h w) := maze.findIdx? (· = '@')
def findGoal (maze : Mat h w Char) : Option (Idx h w) := maze.findIdx? (· = 'S')

def solveMaze (maze : Mat h w Char) : Option Nat := do
  let start ← findStart maze
  let goal ← findGoal maze
  Graph.aStarDist (neighbors maze) (Idx.dist goal) start goal

def solveRegion (region : Region) : Nat :=
  region.filterMap (solveMaze ·.matrix) |>.sum

-- encode positions in the various mazes as Nat to avoid dependent type hell
abbrev Pos k := Vector Nat k
instance : Hashable (Pos k) where
  hash pos := hash pos.toArray

def findStarts (region : Vector Maze k) : Option (Pos k) :=
  region.mapM (fun maze ↦ (findStart maze.matrix).map (fun ij ↦ ij.toFin.val))

def findGoals (region : Vector Maze k) : Option (Pos k) :=
  region.mapM (fun maze ↦ (findGoal maze.matrix).map (fun ij ↦ ij.toFin.val))

def toIdx (maze : Maze) (n : Nat) : Option (Idx maze.height maze.width) :=
  if h : n < maze.height * maze.width then
    some (Idx.ofFin ⟨n, h⟩)
  else
    none

def allDists (maze : Maze) (goal : Nat) : Array Nat :=
  match toIdx maze goal with
  | none => Array.empty
  | some ij =>
    let dists := Graph.distances (neighbors maze.matrix) ij
    -- fallback to very large number for unreachable nodes (should not happen in AoC input)
    Array.ofFn (n := maze.height*maze.width) (fun n ↦ dists.getD (Idx.ofFin n) 100000000)

def heuristicAll (dists : Vector (Array Nat) k) (pos : Pos k) : Nat :=
  Vector.zipWith (fun ds p ↦ ds[p]?.getD 0) dists pos |>.foldl Nat.max 0

def moveSingle (maze : Maze) (n : Nat) (dir : Dir) : Nat :=
  match (toIdx maze n).bind (·.move dir) with
  | none => n
  | some ij => if maze.matrix[ij] = '#' then n else ij.toFin.val

def moveAll (region : Vector Maze k) (pos : Pos k) (dir : Dir) : Option (Pos k) :=
  let pos' : Pos k := Vector.ofFn (fun i ↦ moveSingle region[i] pos[i] dir)
  if pos' = pos then none
  else some pos'

def neighborsAll (region : Vector Maze k) (pos : Pos k) : List (Pos k × Nat) :=
  Dir.values.filterMap (moveAll region pos) |>.map (·, 1)

def solveRegionBroadcastV (region : Vector Maze k) : Option Nat := do
  let starts ← findStarts region
  let goals ← findGoals region
  let hCache : Vector (Array Nat) k := Vector.zipWith allDists region goals
  let graphSize := region.map (fun maze ↦ maze.height * maze.width) |>.prod
  Graph.aStarDistBounded (neighborsAll region) (heuristicAll hCache) starts goals graphSize

def solveRegionBroadcast (region : Region) : Option Nat :=
  solveRegionBroadcastV (region.toArray.toVector)

def part1 (input : InputData) : Nat := (input.map solveRegion).prod
def part2 (input : InputData) : Nat := (input.filterMap solveRegionBroadcast).prod

def sampleRegion := #[
  "###################",
  "#@#...#@....#@....#",
  "#.#.#.#.###.#.#####",
  "#...#.#.#.#.#.#...#",
  "#.#####.#.#.#.#.#.#",
  "#....S#...#S#...#S#",
  "###################",
]

-- #eval  (readRegion sampleRegion).map (fun m ↦ toString m.matrix) |>.forM IO.println
#guard (solveRegion <| readRegion sampleRegion) = 28
#guard (solveRegionBroadcast <| readRegion sampleRegion) = some 21

def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepare part1 part2
