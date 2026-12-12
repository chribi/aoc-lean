import LibAoc.Cli
import LibAoc.Parse
import LibAoc.Matrix

open LibAoc.Parse

-- let's do some bit twiddling: each cell is represented by 8bit:
-- first 4 bits give info if l|u|r|d direction is decided
-- last 4 bits give info if l|u|r|d direction has a trace
def toBits (c : Char) : UInt8 :=
  match c with
  | '#' => 0b1111_0000
  | '|' => 0b1111_0101
  | '-' => 0b1111_1010
  | 'F' => 0b1111_0011
  | '7' => 0b1111_1001
  | 'L' => 0b1111_0110
  | 'J' => 0b1111_1100
  | _   => 0b0000_0000

def cost (c : UInt8) : Nat :=
  match c with
  | 0b1111_0000 => 0
  | 0b1111_0101 => 2
  | 0b1111_1010 => 3
  | 0b1111_0011 => 5
  | 0b1111_1001 => 7
  | 0b1111_0110 => 11
  | 0b1111_1100 => 13
  | _           => 0

def costFactor (ij : Idx h w) : Nat :=
  1 + ij.row.val + ij.col.val * 1000

-- for visualization/debugging
def toChar (c : UInt8) : Char :=
  match c with
  | 0b1111_0000 => '#'
  | 0b1111_0101 => '|'
  | 0b1111_1010 => '-'
  | 0b1111_0011 => 'F'
  | 0b1111_1001 => '7'
  | 0b1111_0110 => 'L'
  | 0b1111_1100 => 'J'
  | _           => '.'

def known : UInt8 := 0b1111_0000
def lMask : UInt8 := 0b1000_1000
def uMask : UInt8 := 0b0100_0100
def rMask : UInt8 := 0b0010_0010
def dMask : UInt8 := 0b0001_0001

-- reduce to the d-Direction component info, and flip the direction, i.e. swap up/down, left/right
def stripAndFlip (c : UInt8) (d : Dir) : UInt8:=
  match d with
  | .left  => (c &&& lMask) >>> 2
  | .up    => (c &&& uMask) >>> 2
  | .right => (c &&& rMask) <<< 2
  | .down  => (c &&& dMask) <<< 2

def canRefine (c : UInt8) : Bool := (c &&& 0b1111_0000) ≠ 0b1111_0000

def validTrace : List UInt8 := [ 0b0101, 0b1010, 0b0011, 0b1001, 0b0110, 0b1100 ]

-- if two (no-)trace directions are known, everything is known
def refineSelf (c : UInt8) :=
  let knownTrace := ((c &&& known) >>> 4) &&& c
  if validTrace.contains knownTrace then
    known ||| knownTrace
  else
    let knownNoTrace := ((c &&& known) >>> 4) &&& ~~~c
    if validTrace.contains knownNoTrace then
      ~~~knownNoTrace
    else c

-- refine with the neighbors: We need to take the *right* side of the *left* neighbor
-- and then flip it to apply it to our *left* side
def refine (c : UInt8) (left up right down : UInt8) :=
  c ||| stripAndFlip left .right
    ||| stripAndFlip up .down
    ||| stripAndFlip right .left
    ||| stripAndFlip down .up

def refineAt (m : Mat h w UInt8) (ij : Idx h w) : Bool × Mat h w UInt8 :=
  let c := m.get ij
  if canRefine c then
    let getNb : Option (Idx h w) → UInt8 := fun x ↦ (m.get <$> x).getD 0b1111_0000
    let c' := refineSelf (refine c (getNb ij.left) (getNb ij.up) (getNb ij.right) (getNb ij.down))
    if c = c' then (false, m) else (true, m.set ij c')
  else
    (false, m)

def refineAll (m : Mat h w UInt8) : Bool × Mat h w UInt8 :=
  Idx.foldl h w (fun (c, m) ij ↦
      let (c', m') := refineAt m ij
      (c ∨ c', m'))
    (false, m)

-- Refine until fuel runs out or nothing was done
-- As each step needs to update at least one cell boundary, this can take at most 4*h*w steps
def repeatRefine (m : Mat h w UInt8) (fuel : Nat := h * w * 4) : Mat h w UInt8 :=
  if fuel = 0 then m
  else
    match refineAll m with
    | (true, m') => repeatRefine m' (fuel - 1)
    | (false, m') => m'

def totalCost (m : Mat h w UInt8) : Nat :=
  Idx.foldl h w (fun acc ij ↦ acc + costFactor ij * cost m[ij]) 0

abbrev InputData := (h w : Nat) × Mat h w UInt8

def prepare (inputLines : Array String) : InputData :=
  let ⟨ h, w, m ⟩ := asMatrix inputLines
  ⟨h, w, m.map toBits⟩

def sample := #[ "...#..", "......", "F...F.", "L..7..", "......", "...#.." ]
def sampleMat := (prepare sample).2.2
def largeSample := #[
  "..........",
  ".|.F..|...",
  "..|....-..",
  "...L.F-..J",
  "L...#...-.",
  ".....-...|",
  "..7#L..|..",
  "|.........",
  "..||..-.-.",
  "..........",
]

def sample2 := #[ "F-7", "|#|", "L-J" ]

#guard totalCost (prepare sample2).2.2 = 50104

#eval IO.println <| toString <| (repeatRefine sampleMat 100).map toChar

def part1 (input : InputData) : Int :=
  let ⟨ _, _, m ⟩ := input
  let m' := repeatRefine m
  totalCost m'

#guard part1 (prepare sample) = 290521
#guard part1 (prepare largeSample) = 1853455

def part2 (input : InputData) : Int := 0

def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepare part1 part2
