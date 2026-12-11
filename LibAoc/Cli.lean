namespace LibAoc.Cli

def aocMain [ToString α] [ToString β]
  (prepare : Array String → ι)
  (part1 : ι → α)
  (part2 : ι → β)
  (args : List String)
  : IO UInt32
  := do
    match args with
    | [] =>
      IO.eprintln "usage: <input file>"
      return 1
    | path :: _ =>
      let lines ← IO.FS.lines path
      let input := prepare lines
      IO.println s!"Part 1: {part1 input}"
      IO.println s!"Part 2: {part2 input}"
      return 0

-- input parser/preparation may return on option
def aocMain' [ToString α] [ToString β]
  (prepare : Array String → Option ι)
  (part1 : ι → α)
  (part2 : ι → β)
  (args : List String)
  : IO UInt32
  := do aocMain prepare (Option.map part1) (Option.map part2) args

end LibAoc.Cli
