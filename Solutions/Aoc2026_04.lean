import LibAoc.Cli

abbrev Barcode := List Char
abbrev InputData := Array Barcode

def prepare (inputLines : Array String) : InputData := inputLines.map String.toList

-- Try to make a program of length l for barcode bc
def mkProgram (bc : Barcode) (l : Nat) : Option Barcode :=
  if bc = [] then
    some []
  else if h : l = 0 then
    none
  else
    haveI : NeZero l := ⟨h⟩
    let start : Vector Char l := Vector.replicate l '?'
    Vector.toList <$> bc.zipIdx.foldlM update start
  where
    update [NeZero l] (p : Vector Char l) (c : Char × Nat) : Option (Vector Char l) :=
      let i : Fin l := Fin.ofNat l c.2 -- implicit modulo here
      if p[i] = c.1 ∨ c.1 = '?' then
        some p
      else if p[i] = '?' then
        some <| p.set i c.1
      else
        none

#eval mkProgram "rgbrgb".toList 3
#eval mkProgram "??rg???".toList 3

def bestProgram (bc : Barcode) : Barcode :=
  List.range bc.length |>.findSome? (mkProgram bc) |>.getD bc

def bestProgramLength (bc : Barcode) : Nat := (bestProgram bc).length

#eval bestProgram "rgbrgbrgbr".toList
#eval bestProgram "?rv".toList
#eval bestProgram "o??v???y".toList
#eval bestProgram "o??v???y".toList
#eval bestProgram "??bg?v??".toList
#eval bestProgram "??b?????".toList
#eval bestProgram "???".toList

def part1 (input : InputData) : Int := input.map bestProgramLength |>.sum
def part2 (input : InputData) : Nat := input.toList.flatten |> bestProgramLength
def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepare part1 part2
