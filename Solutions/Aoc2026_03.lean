import LibAoc.Cli
import LibAoc.Matrix
import LibAoc.Parse

abbrev InputData := AnyMat Char

def prepare (inputLines : Array String) : InputData := LibAoc.Parse.asMatrix inputLines

@[irreducible] def sample1 := prepare #[ "#..#", ".##.", ".##.", "#..#" ]
@[irreducible] def sample2 := prepare #[ "#...#", ".....", "..#.#", ".....", "#.#.#" ]
@[irreducible] def sample3 := prepare #[ "#...#..", ".......", "..#...#", ".......", "#...#..", ".......", "..#...#" ]
@[irreducible] def sample4 := prepare #[ ".##..", ".##.#", ".....", "#.##.", "..##." ]
@[irreducible] def sample5 := prepare #[ "#.#.#", ".....", "#.#.#", ".....", "#.#.#" ]
@[irreducible] def sample6 := prepare #[ "#####", "#####", "#####", "#####", "#####" ]

def Mat.treeAt (m : Mat h w Char) (p : Idx h w) : Bool :=
  m[p] == '#'

def trees (m : Mat h w Char) : List (Idx h w) :=
  FinEnum.toList (Idx h w) |>.filter m.treeAt

def Mat.isTreeSquare (m : Mat h w Char) (topLeft bottomRight: Idx h w) : Bool :=
  topLeft.row < bottomRight.row
  && topLeft.col < bottomRight.col
  && ((bottomRight.row - topLeft.row) : Nat) == ((bottomRight.col - topLeft.col) : Nat)
  && m.treeAt topLeft
  && m.treeAt bottomRight
  && m.treeAt ⟨topLeft.row, bottomRight.col⟩
  && m.treeAt ⟨bottomRight.row, topLeft.col⟩

def countTreeSquares (m : Mat h w Char) (topLeft : Idx h w) : Nat :=
  let sizeBound := min (h - topLeft.row) (w - topLeft.col)
  List.finRange sizeBound |>.countP fun (s : Fin sizeBound) ↦
    m.isTreeSquare topLeft (.ofNats (topLeft.row + s) (topLeft.col + s))

def part1 (m : InputData) : Nat :=
  trees m.matrix |>.map (countTreeSquares m.matrix) |>.sum

#guard part1 sample1 = 2
#guard part1 sample2 = 2
#guard part1 sample3 = 2
#guard part1 sample4 = 2
#guard part1 sample5 = 5
#guard part1 sample6 = 30

def pairs {α : Type u} : List α → List (α × α)
  | [] => []
  | x :: xs => (x, · ) <$> xs ++ pairs xs

#eval pairs [1,2,3,4]

def toSquare (p₁ : Idx h w) (p₂ : Idx h w) : Option (Vector (Idx h w) 4) := do
  -- want p₁ to be top-left of resulting square, and p₂ next in clockwise order
  guard (p₂.col > p₁.col)
  guard (p₂.row ≥ p₁.row)
  let dc : Int := p₂.col - p₁.col
  let dr : Int := p₂.row - p₁.row
  let (p₃ : Idx h w) ← Idx.ofInts? (p₂.row + dc) (p₂.col - dr)
  let (p₄ : Idx h w) ← Idx.ofInts? (p₃.row - dr) (p₃.col - dc)
  return #v[ p₁, p₂, p₃, p₄ ]

def isTreeSquare2 (m : Mat h w Char) (p₁ p₂ : Idx h w) : Bool :=
  match toSquare p₁ p₂ with
  | none => false
  | some corners => corners.all (fun corner ↦ m.treeAt corner)

def part2 (m : AnyMat Char) : Nat :=
  trees m.matrix |> pairs |>.countP fun p ↦ isTreeSquare2 m.matrix p.1 p.2

@[irreducible] def sample2_1 := prepare #[
  "#..#..#",
  ".......",
  ".......",
  "#..#..#",
  ".......",
  ".......",
  "#..#..#"]

@[irreducible] def sample2_2 := prepare #[
  "..#....",
  "....#..",
  ".#....#",
  "...#...",
  "#....#.",
  "..#....",
  "....#.."]

#guard part2 sample2_1 = 6
#guard part2 sample2_2 = 6

def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepare part1 part2
