import LibAoc.Cli

abbrev InputData := Array Int

def readLine (line : String) : Option Int :=
  match line.front, (line.drop 1).toNat? with
  | _, none => none
  | 'L', some n => some (-n)
  | 'R', some n => some n
  | _, _ => none

-- #eval readLine "L12"
-- #eval readLine "R17"
-- #eval readLine ""
-- #eval readLine "F123"

def prepare (inputLines : Array String) : InputData := inputLines.filterMap readLine

def part1 (input : InputData) : Int :=
  input.foldl update (50, 0) |>.2
  where update (s : Int × Int) (rot : Int) : Int × Int :=
    let (current, count) := s
    let next := (current + rot) % 100
    (next, if next == 0 then count + 1 else count)

def countClicks (a b : Int) : Int :=
  if a < b
    then b / 100 - a / 100
    else (-b) / 100 - (-a) / 100

#guard countClicks 0 99 == 0
#guard countClicks 0 100 == 1
#guard countClicks (-1) 100 == 2
#guard countClicks (-99) 0 == 1
#guard countClicks (-234) (-611) == 4
#guard countClicks 55 100 == 1
#guard countClicks 100 55 == 0
#guard countClicks 100 50 == 0

def part2 (input : InputData) : Int :=
  input.foldl update (50, 0) |>.2
  where update (s : Int × Int) (rot : Int) : Int × Int :=
    let (current, count) := s
    let next := current + rot
    (next, count + countClicks current next)

def sampleInput : Array String := #[ "L68", "L30", "R48", "L5", "R60", "L55", "L1", "L99", "R14", "L82" ]
#guard (sampleInput |> prepare |> part1) == 3
#guard (sampleInput |> prepare |> part2) == 6

def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepare part1 part2
