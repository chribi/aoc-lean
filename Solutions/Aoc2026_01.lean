import LibAoc.Cli

abbrev InputData := List Nat

def prepare (inputLines : Array String) : InputData
  := inputLines.toList.filterMap fun line ↦ line.toNat?

def rawSampleInput := #[ "57", "57", "55", "57", "76", "78", "57", "45", "43", "78", "43", "76", "43", "78", "57", "45", "57", "76", "43", "43", "76", ]
def sampleInput := prepare rawSampleInput

def counts [BEq α] (l : List α) : List (α × Nat) :=
  l.eraseDups.map fun elt ↦ (elt, l.count elt)

def rankByCount [BEq α] (l : List α) : List α :=
  counts l |>.mergeSort (fun (_, ca) (_, cb) ↦ ca ≥ cb) |>.map Prod.fst

#eval counts sampleInput
#eval rankByCount sampleInput

def part1 (input : InputData) : Nat :=
  rankByCount input |>.take 3 |>.foldl (· * ·) 1

#eval part1 sampleInput

def part2 (input : InputData) : Nat :=
  rankByCount input |>.reverse |>.take 3 |>.foldl (· * ·) 1

#eval part2 sampleInput

def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepare part1 part2
