import LibAoc.Cli

abbrev InputData := Array String

def prepare (inputLines : Array String) : InputData := inputLines

def part1 (input : InputData) : Int := 0

#eval part1 [ "test", "data" ]

def part2 (input : InputData) : Int := 0

def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepare part1 part2
