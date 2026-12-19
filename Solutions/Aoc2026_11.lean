import LibAoc.Cli
import LibAoc.Parse
import LibAoc.Ranges

open LibAoc.Parse

inductive Condition where
  | none
  | lt (arg : Int)
  | gt (arg : Int)
  deriving Repr, DecidableEq

inductive Instruction where
  | add (arg : Int) (c : Condition)
  | sub (arg : Int) (c : Condition)
  deriving Repr, DecidableEq

abbrev InputData := List Instruction

-- parsing
def parseCondition (cond : List String) : Option Condition :=
  match cond with
  | [] => pure .none
  | [ "if", "acc", "<", x ] => .lt <$> x.toInt?
  | [ "if", "acc", ">", x ] => .gt <$> x.toInt?
  | _ => failure

def parseInstruction (s : String) : Option Instruction :=
  match (words s).drop 2 with -- drop the initial "acc = " present in all instructions
  | "acc"::"+"::arg::cond => .add <$> arg.toInt? <*> parseCondition cond
  | arg::"-"::"acc"::cond => .sub <$> arg.toInt? <*> parseCondition cond
  | _ => failure

def prepare (inputLines : Array String) : InputData :=
  inputLines.toList.filterMap parseInstruction

-- evaluation
def evalCond (acc : Int) (cond : Condition) : Bool :=
  match cond with
  | .none => true
  | .lt arg => acc < arg
  | .gt arg => acc > arg

def eval (acc : Int) (instr : Instruction) : Int :=
  match instr with
  | .add arg cond => if evalCond acc cond then arg + acc else acc
  | .sub arg cond => if evalCond acc cond then arg - acc else acc

def evalProgram (acc : Int) (instrs : List Instruction) : Int :=
  instrs.foldl eval acc

def sampleInput := #[
  "acc = acc + 48 if acc < 460",
  "acc = 1538 - acc",
  "acc = 2109 - acc if acc > 1055",
  "acc = acc + 513",
  "acc = acc + -8 if acc > 1554",
  "acc = 3937 - acc",
  "acc = 4773 - acc if acc > 2385",
  "acc = acc + 1 if acc > 2380",
  "acc = 4765 - acc if acc < 2382",
  "acc = acc + -1 if acc < 2384",
  "acc = 4769 - acc if acc < 2385",
  "acc = acc + -359",
]

-- part 2: slow solution
def filterCond (cond : Condition) (prevAcc acc : Int) : List Int :=
  let x0 := if evalCond prevAcc cond then [prevAcc] else []
  let x1 := if evalCond acc cond then [] else [acc]
  x0 ++ x1

def previous (acc : Int) (instr : Instruction) : List Int :=
  match instr with
  | .add arg cond => filterCond cond (acc - arg) acc
  | .sub arg cond => filterCond cond (arg - acc) acc

def previousSet (accs : Std.HashSet Int) (instr : Instruction) : Std.HashSet Int :=
  let next := accs.fold (fun prevAccs acc ↦ prevAccs.insertMany (previous acc instr)) {}
  dbg_trace s!"size = {next.size}"
  dbg_trace s!"elts= {repr next}"
  next

def backwardsEval (finalAcc : Int) (instr : List Instruction) : Std.HashSet Int :=
  let init := singleton finalAcc
  instr.reverse.foldl previousSet init

-- faster solution

def filterCondRanges (cond : Condition) (prevAcc acc : Std.Rco Int) : List (Std.Rco Int) :=
  match cond with
  | .none   => [prevAcc]
  -- NOTE: empty ranges (i.e lower >= upper) are filtered during RangeSet.insert
  | .lt arg =>
      let r0 := .mk prevAcc.lower (min prevAcc.upper arg)
      let r1 := .mk (max acc.lower arg) acc.upper
      [r0, r1]
  | .gt arg =>
      let r0 := .mk (max prevAcc.lower (arg + 1)) prevAcc.upper
      let r1 := .mk acc.lower (min acc.upper (arg + 1))
      [r0, r1]


def previousRange (accRange : Std.Rco Int) (instr : Instruction) : List (Std.Rco Int) :=
  match instr with
  | .add arg cond => filterCondRanges cond (.mk (accRange.lower - arg) (accRange.upper - arg)) accRange
  | .sub arg cond => filterCondRanges cond (.mk (arg - accRange.upper + 1) (arg - accRange.lower + 1)) accRange

def previousRanges (s : RangeSet Int) (instr : Instruction) : RangeSet Int :=
  s.toList.foldl (fun s' r ↦ s'.insertMany (previousRange r instr)) RangeSet.empty

def backwardsRanges (finalAcc : Int) (instr : List Instruction) : RangeSet Int :=
  let init := RangeSet.ofList [finalAcc...<(finalAcc + 1)]
  instr.reverse.foldl previousRanges init

def part1 (input : InputData) : Int := evalProgram 2026 input
--def part2 (input : InputData) : Int := (backwardsEval 2026 input).size
def part2 (input : InputData) : Int := (backwardsRanges 2026 input).size

#guard part1 (prepare sampleInput) = 3545
#guard part2 (prepare sampleInput) = 40

def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepare part1 part2
