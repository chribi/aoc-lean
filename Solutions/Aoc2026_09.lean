import LibAoc.Cli
import LibAoc.Parse
import LibAoc.Matrix
import LibAoc.SUnionFind

open LibAoc.Parse

-- let's do some bit twiddling: each cell is represented by 8bit:
-- first 4 bits give info if l|u|r|d direction is decided
-- last 4 bits give info if l|u|r|d direction has a trace
def toBits (c : Char) : UInt8 :=
  match c with
  | '#' => 0b1111_0000
  | '|' => 0b1111_0101
  | '-' => 0b1111_1010
  | 'F' => 0b1111_0011
  | '7' => 0b1111_1001
  | 'L' => 0b1111_0110
  | 'J' => 0b1111_1100
  | _   => 0b0000_0000


section CostCalculation

def cost (c : UInt8) : Nat :=
  match c with
  | 0b1111_0000 => 0
  | 0b1111_0101 => 2
  | 0b1111_1010 => 3
  | 0b1111_0011 => 5
  | 0b1111_1001 => 7
  | 0b1111_0110 => 11
  | 0b1111_1100 => 13
  | _           => 0

def costFactor (ij : Idx h w) : Nat :=
  1 + ij.row.val + ij.col.val * 1000

def totalCost (m : Mat h w UInt8) : Nat :=
  Idx.foldl h w (fun acc ij ↦ acc + costFactor ij * cost m[ij]) 0

end CostCalculation

-- for visualization/debugging
def toChar (c : UInt8) : Char :=
  match c with
  | 0b1111_0000 => '#'
  | 0b1111_0101 => '|'
  | 0b1111_1010 => '-'
  | 0b1111_0011 => 'F'
  | 0b1111_1001 => '7'
  | 0b1111_0110 => 'L'
  | 0b1111_1100 => 'J'
  | _           => '.'

def knownMask : UInt8 := 0b1111_0000
def traceMask : UInt8 := 0b0000_1111

def flipDirs (c : UInt8) : UInt8 :=
  ((c &&& 0b1100_1100) >>> 2)
  ||| ((c &&& 0b0011_0011) <<< 2)

def toMask : Dir → UInt8
  | .left  => 0b1000_1000
  | .up    => 0b0100_0100
  | .right => 0b0010_0010
  | .down  => 0b0001_0001

def fromMask : UInt8 → Option Dir
  | 0b1000 => some .left
  | 0b0100 => some .up
  | 0b0010 => some .right
  | 0b0001 => some .down
  | _      => none

-- reduce to the d-Direction component info, and flip the direction, i.e. swap up/down, left/right
def stripAndFlip (c : UInt8) (d : Dir) : UInt8 :=
  flipDirs (c &&& (toMask d))

def canRefine (c : UInt8) : Bool := (c &&& knownMask) ≠ knownMask

def validTrace : List UInt8 := [ 0b0101, 0b1010, 0b0011, 0b1001, 0b0110, 0b1100 ]

-- if two (no-)trace directions are known, everything is known
def refineSelf (c : UInt8) :=
  let knownTrace := ((c &&& knownMask) >>> 4) &&& c
  if validTrace.contains knownTrace then
    knownMask ||| knownTrace
  else
    let knownNoTrace := ((c &&& knownMask) >>> 4) &&& ~~~c
    if validTrace.contains knownNoTrace then
      ~~~knownNoTrace
    else c

-- refine with the neighbors: We need to take the *right* side of the *left* neighbor
-- and then flip it to apply it to our *left* side
def refine (c : UInt8) (left up right down : UInt8) :=
  c ||| stripAndFlip left .right
    ||| stripAndFlip up .down
    ||| stripAndFlip right .left
    ||| stripAndFlip down .up

def refineAt (m : Mat h w UInt8) (ij : Idx h w) : Bool × Mat h w UInt8 :=
  let c := m.get ij
  if canRefine c then
    let getNb : Option (Idx h w) → UInt8 := fun x ↦ (m.get <$> x).getD 0b1111_0000
    let c' := refineSelf (refine c (getNb ij.left) (getNb ij.up) (getNb ij.right) (getNb ij.down))
    if c = c' then (false, m) else (true, m.set ij c')
  else
    (false, m)

def refineAll (m : Mat h w UInt8) : Bool × Mat h w UInt8 :=
  Idx.foldl h w (fun (c, m) ij ↦
      let (c', m') := refineAt m ij
      (c ∨ c', m'))
    (false, m)

-- Refine until fuel runs out or nothing was done
-- As each step needs to update at least one cell boundary, this can take at most 4*h*w steps
def repeatRefine (m : Mat h w UInt8) (fuel : Nat := h * w * 4) : Mat h w UInt8 :=
  if fuel = 0 then m
  else
    match refineAll m with
    | (true, m') => repeatRefine m' (fuel - 1)
    | (false, m') => m'

section Part2

def isKnownTrace (c : UInt8) : Bool :=
  (c &&& knownMask) = knownMask ∧ (c &&& traceMask) ≠ 0

def connected (m : Mat h w UInt8) (ij : Idx h w) : List (Idx h w) :=
  Dir.values.filterMap (fun dir ↦
    if ((toMask dir) &&& m[ij] &&& traceMask) ≠ 0 then
      ij.move dir
    else none)

abbrev Components h w := SUnionFind (h*w)

def Components.merge (components : Components h w) (ij ij' : Idx h w) : Components h w :=
  components.union ij.toFin ij'.toFin

def Components.update (components : Components h w) (m : Mat h w UInt8) : Components h w :=
  Idx.foldl h w (init := components) fun cs ij ↦
    (connected m ij).foldl (fun cs' ij' ↦ cs'.merge ij ij') cs

structure SolveState h w where
  map : Mat h w UInt8
  components : Components h w

abbrev SolveStateM h w := StateM (SolveState h w)

def modifyMap (f : Mat h w UInt8 → Mat h w UInt8) : SolveStateM h w Unit :=
  modify (fun s ↦ { s with map := f s.map })
def modifyComponents (f : Components h w → Components h w) : SolveStateM h w Unit :=
  modify (fun s ↦ { s with components := f s.components })

def getMap (ij : Idx h w) : SolveStateM h w UInt8 := (·.map[ij]) <$> get
def setMap (ij : Idx h w) (v : UInt8) : SolveStateM h w Unit := modifyMap (·.set ij v)

def findComponent (ij : Idx h w) : SolveStateM h w (Fin (h*w)) := do
  let s ← get
  let ⟨cs', comp⟩  := s.components.find ij.toFin
  set { s with components := cs' }
  return comp

def mergeComponents (ij ij' : Idx h w) : SolveStateM h w Unit := modifyComponents (·.merge ij ij')
def updateComponents : SolveStateM h w Unit := do
  let s ← get
  set { s with components := s.components.update s.map }

-- refine by eliminating connections that would result in a closed loop
def refineNoLoopAtM (ij : Idx h w) : SolveStateM h w Bool := do
  let v ← getMap ij
  let comp ← findComponent ij
  -- look at cells which are not yet resolved
  if isKnownTrace v then return false
  let forbiddenDirections ← Dir.values.filterM (fun d ↦ do
      let dKnown := toMask d &&& knownMask
      if (dKnown &&& ~~~v) = dKnown then
        -- d is unknown for ij
        match ij.move d with
        | none => return false
        | some ij' => do
            let comp' ← findComponent ij'
            return comp = comp'
      else return false)
  if forbiddenDirections = [] then return false
  let vn := forbiddenDirections.foldl (fun v' d ↦ v' ||| (toMask d &&& knownMask)) v
  setMap ij vn
  return true

def refineNoLoops : SolveStateM h w Bool :=
  Idx.foldlM h w (fun c ij ↦ do
      let c' ← refineNoLoopAtM ij
      return c ∨ c')
    false

def repeatRefineNoLoops (fuel : Nat := h * w * 4) : SolveStateM h w Unit := do
  if fuel = 0 then return ()
  else
    modifyMap repeatRefine
    updateComponents
    match ← refineNoLoops with
    | true => repeatRefineNoLoops (fuel - 1)
    | false => return ()

def refineColored (m : Mat h w UInt8) : SolveState h w :=
  let m' := repeatRefine m
  let cm := Components.update (SUnionFind.init (h*w)) m'
  let s := SolveState.mk m' cm
  (repeatRefineNoLoops.run s).2

end Part2

abbrev InputData := AnyMat UInt8

def prepare (inputLines : Array String) : InputData :=
  let ⟨ h, w, m ⟩ := asMatrix inputLines
  ⟨h, w, m.map toBits⟩

def sample := #[ "...#..", "......", "F...F.", "L..7..", "......", "...#.." ]
def sampleMat := (prepare sample).matrix
def largeSample := #[
  "..........",
  ".|.F..|...",
  "..|....-..",
  "...L.F-..J",
  "L...#...-.",
  ".....-...|",
  "..7#L..|..",
  "|.........",
  "..||..-.-.",
  "..........",
]

def sample2 := #[ "F-7", "|#|", "L-J" ]

#guard totalCost (prepare sample2).matrix = 50104

#eval IO.println <| toString <| (repeatRefine sampleMat 100).map toChar

def debugColor (c : Option Nat) : Char :=
  match c with
  | none => '.'
  | some c' => Char.ofNat ('A'.toNat + c' % 26)

def debugPrintPart2 (input : Array String) := do
  let ⟨m, _⟩ := refineColored (prepare input).matrix
  IO.println (toString <| m.map toChar)

-- #eval debugPrintPart2 sample
-- #eval debugPrintPart2 largeSample

def part1 (input : InputData) : Int :=
  let ⟨ _, _, m ⟩ := input
  let m' := repeatRefine m
  totalCost m'

#guard part1 (prepare sample) = 290521
#guard part1 (prepare largeSample) = 1853455

def part2 (input : InputData) : Int :=
  let ⟨ _, _, m ⟩ := input
  let ⟨ m', _⟩ := refineColored m
  totalCost m'

#guard part2 (prepare sample) = 662985
#guard part2 (prepare largeSample) = 2663193

def main : List String → IO UInt32 := LibAoc.Cli.aocMain prepare part1 part2
