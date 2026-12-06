import LibAoc.Cli
import LibAoc.Parse
import Std.Data.HashSet
import Mathlib.Data.Nat.Digits.Defs

open LibAoc.Parse

inductive Button where
  | append (n : Fin 10)
  | mul (n : Fin 10)
  | div (n : Fin 10) (hn : n ≠ 0)
  | subst (l : Fin 10) (r : Fin 10)
  | oct
  | bksp
  deriving Repr

abbrev InputData := List Button

section Parsing

def unbracket (s : String) : Option String :=
  if s.startsWith '[' && s.endsWith ']' then
    some (s.dropEnd 1 |>.drop 1).toString
  else none

def digit (c : Char) : Option (Fin 10) :=
  let n := c.toNat - '0'.toNat
  if h : c.isDigit ∧ n < 10 then some ⟨ n, h.2 ⟩ else none

def parseButton (s : String) : Option Button := do
  let s' ← unbracket s
  match s'.toList with
  | [ d ] => Button.append (← digit d)
  | [ '*', d ] => Button.mul (← digit d)
  | [ '/', d ] => do let n ← digit d ; if hn : n ≠ 0 then return .div n hn else failure
  | [ l, '-', '>', r ] => Button.subst (← digit l) (← digit r)
  | [ 'o', 'c', 't' ] => Button.oct
  | [ 'b', 'k', 's', 'p' ] => Button.bksp
  | _ => failure

def prepareLine (input : String) : InputData :=
  input |> words |>.filterMap parseButton

def prepare (inputLines : Array String) : InputData :=
  inputLines |> asSingleLine |> prepareLine

def sampleButtons := prepareLine "[9] [*9] [/2] [1->9] [oct] [bksp]"
#eval sampleButtons

end Parsing

-- ensure that .subst 0 5 works as specified
def Nat.digits' (b : Nat) (n : Nat) : List Nat := if n = 0 then [0] else Nat.digits b n

def pressButton (n : Nat) (btn : Button) : Nat :=
  match btn with
  | .append k => n * 10 + k.toNat
  | .mul k => n * k.toNat
  | .div k _ => n / k
  | .subst l r => Nat.ofDigits 10 (Nat.digits' 10 n |>.map fun d ↦ if d == l.toNat then r.toNat else d)
  | .oct => Nat.ofDigits 10 (Nat.digits 8 n)
  | .bksp => n / 10

#eval pressButton 5 (Button.mul 3)
#eval pressButton 123 (Button.append 4)
#eval pressButton 123 (Button.div 2 (by decide))
#eval pressButton 123 (Button.div 2 (by decide))
#eval pressButton 1234321 (Button.subst 2 7)
#eval pressButton 0 (Button.subst 0 7)
#eval pressButton 123 Button.oct
#eval pressButton 123 Button.bksp

def pressButtons (n : Nat) (btns : List Button) : Nat := btns.foldl pressButton n

def getNumbers (btns : List Button) (maxPresses: Nat) : Std.HashSet Nat := Id.run do
  let mut nums : Std.HashSet Nat := { 0 }
  let mut newNums := nums.toList
  for _ in [0:maxPresses] do
    let mut nextNew := []
    for n in newNums do
      for btn in btns do
        let k := pressButton n btn
        if nums.contains k then continue
        nums := nums.insert k
        nextNew := k :: nextNew
    newNums := nextNew
  return nums

def part1 (input : InputData) : Nat := getNumbers input 3 |>.toList.sum

#guard part1 sampleButtons = 4268

def getNumbers2 (btns : List Button) : Std.HashSet Nat := Id.run do
  let mut nums : Std.HashSet Nat := { 0 }
  let mut newNums := nums.toList
  while newNums ≠ [] do
    let mut nextNew := []
    for n in newNums do
      for btn in btns do
        let k := pressButton n btn
        if k > 9999 ∨ nums.contains k then continue
        nums := nums.insert k
        nextNew := k :: nextNew
    newNums := nextNew
  return nums

def part2 (input : InputData) : Int := getNumbers2 input |>.toList.sum

#guard part2 sampleButtons = 35332647

def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepare part1 part2
