import LibAoc.Cli
import LibAoc.Parse
open LibAoc.Parse

structure InputData where
  seed : Array Char
  start : Nat
  length : Nat
  nonEmpty : seed.size > 0
  deriving Repr

def prepare (input : Array String) : Option InputData := do
  let seed ← (·.toList.toArray) <$> (input[0]? <&> words >>= (·[1]?)) -- that syntax though ...
  let start ← input[1]? <&> getNats >>= (·[0]?)
  let length ← input[2]? <&> getNats >>= (·[0]?)
  if h : seed.size > 0 then
    return .mk seed start length h
  else
    none

-- step seed (n+1) := step seed n ++ reverse (step seed n)[n .. n + n + 1]
-- length (step seed n) = length seed + n*(n+1)/2

-- min k where length (step seed k) > n
def stepOf (seedSize n : Nat) : Nat :=
  if n < seedSize then 0
  else (Nat.sqrt (8 * (n - seedSize) + 1) + 1) / 2

-- index into infinite expansion of the seed. Use fuel / '?' to avoid proving termination for now
def fueledExpand (seed : Array Char) (n : Nat) (fuel : Nat) : Char :=
  if fuel = 0 then
    '?'
  else if h : n < seed.size then
    seed[n]
  else
    let k := stepOf seed.size n
    let i' := n - (k - 1) * k / 2 - seed.size
    let n' := 2 * (k - 1) - i'
    fueledExpand seed n' (fuel - 1)

def expand (seed : Array Char) (n : Nat) := fueledExpand seed n n

def solve (p :  InputData) : String :=
  List.range' (p.start - 1) (p.length) |>.map (expand p.seed) |> String.ofList

def part1 := solve
def part2 (input : InputData) : String := solve { input with start := input.start + 100000000000000 }

def sample : InputData := .mk "abcde".toList.toArray 60 8 (by decide)

#guard part1 sample = "dceacbed"
#guard part2 sample = "edebcaac"

def main : List String → IO UInt32 := LibAoc.Cli.aocMain' prepare part1 part2
