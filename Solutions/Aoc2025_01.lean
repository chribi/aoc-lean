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

-- some useless lean formalization/proofs

-- clicksRight / clicksLeft : spec implementation, real implementation must match
def clicksRight (current : Int) (rightRot : Nat) : Nat :=
  match rightRot with
  | 0 => 0
  | n + 1 => clicksRight (current + 1) n + (if (current + 1) % 100 = 0 then 1 else 0)

def clicksLeft (current : Int) (leftRot : Nat) : Nat :=
  match leftRot with
  | 0 => 0
  | n + 1 => clicksLeft (current - 1) n + (if (current - 1) % 100 = 0 then 1 else 0)

def countClicksSpecification (a b : Int) : Nat :=
  if a < b
    then clicksRight a (Int.toNat <| b - a)
    else clicksLeft a (Int.toNat <| a - b)

theorem clicksRight_formula (a : Int) (n : Nat) :
    clicksRight a n = (a + n) / 100 - a / 100 := by
  induction n generalizing a with
  | zero => simp [clicksRight]
  | succ k ih =>
      have ihn := ih (a + 1)
      simp only [clicksRight]
      split <;> omega

theorem clicksLeft_formula (a : Int) (n : Nat) :
    clicksLeft a n = (- (a - n)) / 100 - (-a) / 100 := by
  induction n generalizing a with
  | zero => simp [clicksLeft]
  | succ k ih =>
      have ihp := ih (a - 1)
      simp only [clicksLeft]
      split <;> omega

theorem countClicks_eq_Specification (a b : Int) :
    countClicks a b = countClicksSpecification a b := by
  unfold countClicks countClicksSpecification
  by_cases dir : a < b
  · simp only [dir, ↓reduceIte, clicksRight_formula]
    omega
  · simp only [dir, ↓reduceIte, clicksLeft_formula]
    omega

