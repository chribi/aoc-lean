import LibAoc.Cli
import LibAoc.Map2d

abbrev InputData := Map2d Char

def prepare (inputLines : Array String) : InputData := Map2d.ofStrings inputLines

@[irreducible] def sample1 := prepare #[ "#..#", ".##.", ".##.", "#..#" ]
@[irreducible] def sample2 := prepare #[ "#...#", ".....", "..#.#", ".....", "#.#.#" ]
@[irreducible] def sample3 := prepare #[ "#...#..", ".......", "..#...#", ".......", "#...#..", ".......", "..#...#" ]
@[irreducible] def sample4 := prepare #[ ".##..", ".##.#", ".....", "#.##.", "..##." ]
@[irreducible] def sample5 := prepare #[ "#.#.#", ".....", "#.#.#", ".....", "#.#.#" ]
@[irreducible] def sample6 := prepare #[ "#####", "#####", "#####", "#####", "#####" ]

def Map2d.treeAt (m : Map2d Char) (p : m.Pos) : Bool :=
  m.getP p == '#'

def trees (m : Map2d Char) : List m.Pos :=
  FinEnum.toList (m.Pos) |>.filter m.treeAt

def Map2d.isTreeSquare (m : Map2d Char) (topLeft bottomRight: m.Pos) : Bool :=
  topLeft.row < bottomRight.row
  && topLeft.col < bottomRight.col
  && ((bottomRight.row - topLeft.row) : Nat) == ((bottomRight.col - topLeft.col) : Nat)
  && m.treeAt topLeft
  && m.treeAt bottomRight
  && m.treeAt ⟨topLeft.row, bottomRight.col⟩
  && m.treeAt ⟨bottomRight.row, topLeft.col⟩

def countTreeSquares (m : Map2d Char) (topLeft : m.Pos) : Nat :=
  let sizeBound := min (m.height - topLeft.row) (m.width - topLeft.col)
  List.finRange sizeBound |>.countP fun (s : Fin sizeBound) ↦
    m.isTreeSquare topLeft (.of (topLeft.row + s) (topLeft.col + s))

def part1 (m : Map2d Char) : Nat :=
  trees m |>.map (countTreeSquares m) |>.sum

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

def toSquare (p₁ : Pos2d h w) (p₂ : Pos2d h w) : Option (Vector (Pos2d h w) 4) := do
  -- want p₁ to be top-left of resulting square, and p₂ next in clockwise order
  guard (p₂.col > p₁.col)
  guard (p₂.row ≥ p₁.row)
  let dc : Int := p₂.col - p₁.col
  let dr : Int := p₂.row - p₁.row
  let (p₃ : Pos2d h w) ← Pos2d.ofInts? (p₂.row + dc) (p₂.col - dr)
  let (p₄ : Pos2d h w) ← Pos2d.ofInts? (p₃.row - dr) (p₃.col - dc)
  return #v[ p₁, p₂, p₃, p₄ ]

def isTreeSquare2 (m : Map2d Char) (p₁ p₂ : m.Pos) : Bool :=
  match toSquare p₁ p₂ with
  | none => false
  | some corners => corners.all (fun corner ↦ m.treeAt corner)

def part2 (m : Map2d Char) : Nat :=
  trees m |> pairs |>.countP fun p ↦ isTreeSquare2 m p.1 p.2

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
