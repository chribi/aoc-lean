import LibAoc.Cli


def colors := [ 'r', 'o', 'y', 'g', 'b', 'v' ]

abbrev ColorIdx := Fin colors.length
abbrev InputData := List ColorIdx

instance : NeZero (colors.length) := ⟨ by decide ⟩

def colorToNat (c : Char) : Option ColorIdx := colors.finIdxOf? c

def prepareLine (inputLine : String) : InputData := inputLine.toList.filterMap colorToNat
def prepare (inputLines : Array String) : InputData := inputLines.getD 0 "" |> prepareLine

def steps (start : ColorIdx) (to : ColorIdx) : Nat :=
  if start < to
    then to - start
    else colors.length - (start - to)

def part1 (input : InputData) : Nat := input.foldl walk (0, 0) |>.snd
  where walk (state : ColorIdx × Nat) (to : ColorIdx) : ColorIdx × Nat :=
    (to, state.snd + steps state.fst to)

#eval part1 (prepareLine "roygbv")
#eval part1 (prepareLine "vbgyor")
#eval part1 (prepareLine "vvvvvv")

def getAll (c : ColorIdx) (input : InputData) : InputData := List.replicate (input.count c) c
def getAllC (c : Char) (input : InputData) : InputData :=
  match colorToNat c with
  | some c' => getAll c' input
  | none => []

def rearrange (input : InputData) : InputData :=
  getAllC 'r' input
  ++ getAllC 'v' input
  ++ getAllC 'b' input
  ++ getAllC 'g' input
  ++ getAllC 'y' input
  ++ getAllC 'o' input

def part2 (input : InputData) : Nat := part1 (rearrange input)

#eval part2 (prepareLine "vrvbvg")
#eval part2 (prepareLine "groovyyoyo")
#eval part2 (prepareLine "roygbvroygbvroygbv")

def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepare part1 part2
