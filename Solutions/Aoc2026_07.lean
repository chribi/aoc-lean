import LibAoc.Cli
import LibAoc.Parse
import LibAoc.SysLinEq

import Mathlib.Data.Rat.Init

open LibAoc.Parse

abbrev Pos := ℚ × ℚ

inductive Instruction where
  | isAt (x : String) (p : Pos)
  | isRelative (x : String) (d : Pos) (y : String)
  | isBetween (x : String) (y1 y2 : String)

def parsePos (s : String) : Option Pos :=
  match getInts s with
  | [ x, y ] => some (x, y)
  | _ => none

def parseInstruction (s : String) : Option Instruction :=
  match words s with
  | [ x, "is", "at", pos ] => do pure <| .isAt x (← parsePos pos)
  | [ x, "is", dist, "from", y ] => do pure <| .isRelative x (← parsePos dist) y
  | [ x, "is", "between", y1, "and", y2 ] => pure <| .isBetween x y1 y2
  | _ => none

def vx (var : String) : String := var ++ ".x"
def vy (var : String) : String := var ++ ".y"

-- each instruction gives two linear equations (x / y coordinate)
def toLinEqs : Instruction → List LinEq
  | .isAt a p =>
      [ .mk [(vx a, 1)] p.1,
        .mk [(vy a, 1)] p.2 ]
  | .isRelative a p b =>
      [ .mk [(vx a, 1), (vx b, -1)] p.1,
        .mk [(vy a, 1), (vy b, -1)] p.2 ]
  | .isBetween a b1 b2 =>
      [ .mk [(vx a, 1), (vx b1, -1/2), (vx b2, -1/2)] 0,
        .mk [(vy a, 1), (vy b1, -1/2), (vy b2, -1/2)] 0 ]

def buildSLE (input : Array String) : SysLinEq :=
  input.toList.filterMap parseInstruction |>.flatMap toLinEqs

abbrev Solution := Std.HashMap String ℚ

def prepare (input : Array String) : Option Solution :=
  buildSLE input |>.solve?

def getPos (solution : Solution) (var : String) : Option (Int × Int) := do
  let x ← solution.get? (vx var)
  let y ← solution.get? (vy var)
  guard x.isInt
  guard y.isInt
  return (x.num, y.num)

def format (result : Option (Int × Int)) : String :=
  match result with
  | none => "?????"
  | some r => s!"{r.1},{r.2}"

def part1 (s : Solution) : String := format <| getPos s "SHOVEL"
def part2 (s : Solution) : String := format <| getPos s "X"

def sample := #[
  "A is at 10606,13707",
  "B is +17,-161 from A",
  "C is -91,+60 from D",
  "E is at 10379,13888",
  "G is +0,-0 from H",
  "SHOVEL is between F and C",
  "F is at 9960,13817",
  "D is between E and B",
]

#guard part1 <$> prepare sample = some "10185,13797"

def main : List String → IO UInt32 := LibAoc.Cli.aocMain' prepare part1 part2
