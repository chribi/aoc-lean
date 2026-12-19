namespace LibAoc.Cli

def aocMainIO (prepare : Array String → ι) (exec : ι → IO Unit) (args : List String) : IO UInt32
  := do
    match args with
    | [] =>
      IO.eprintln "usage: <input file>"
      return 1
    | path :: _ =>
      let lines ← IO.FS.lines path
      let input := prepare lines
      exec input
      return 0

def aocMainIO' (prepare : Array String → Option ι) (exec : ι → IO Unit) : List String → IO UInt32 :=
  aocMainIO prepare fun input ↦
    match input with
    | none => IO.println "Invalid input"
    | some input' => exec input'

def aocMain [ToString α] [ToString β]
  (prepare : Array String → ι)
  (part1 : ι → α)
  (part2 : ι → β)
  : List String → IO UInt32
  := aocMainIO prepare fun input ↦ do
      IO.println s!"Part 1: {part1 input}"
      IO.println s!"Part 2: {part2 input}"

def aocMain' [ToString α] [ToString β]
  (prepare : Array String → Option ι)
  (part1 : ι → α)
  (part2 : ι → β)
  : List String → IO UInt32
  := aocMainIO' prepare fun input ↦ do
      IO.println s!"Part 1: {part1 input}"
      IO.println s!"Part 2: {part2 input}"

end LibAoc.Cli
