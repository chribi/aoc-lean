import Std.Data.TreeMap

-- ranges are stored as map lower -> upper
structure RangeSet α [Ord α] where
  ranges : Std.TreeMap α α
  deriving Repr, BEq

namespace RangeSet

variable [Ord α]

private def toRco (r : α × α) : Std.Rco α := .mk r.1 r.2

def empty : RangeSet α := .mk {}

def contains (s : RangeSet α) (x : α) : Bool :=
  match s.ranges.getEntryLE? x with
  | none => false
  | some range => compare x range.2 = .lt

def getContainingRco? (s : RangeSet α) (x : α) : Option (Std.Rco α) :=
  match s.ranges.getEntryLE? x with
  | none => none
  | some range => if compare x range.2 = .lt then some (toRco range) else none

instance : Membership α (RangeSet α) where
  mem s x := s.contains x

instance (s : RangeSet α) (x : α) : Decidable (x ∈ s) :=
  inferInstanceAs (Decidable (s.contains x = true))

def toList (s : RangeSet α) : List (Std.Rco α) :=
  s.ranges.toList.map toRco

def numRanges (s : RangeSet α) : Nat := s.ranges.size

def size [Std.Rxo.HasSize α] (s : RangeSet α) : Nat :=
  s.ranges.foldl (init := 0) (fun acc rlo rhi ↦ acc + (Std.Rco.mk rlo rhi).size)

def insert (s : RangeSet α) (r : Std.Rco α) : RangeSet α :=
  if compare r.lower r.upper ≠ .lt then s
  else
    -- can't use s.getContainingRco? here, otherwise we would not merge an interval touching below
    let lowerAbsorbed := s.ranges.getEntryLE? r.lower |>.bind fun range ↦
        if (compare r.lower range.2).isLE then some range.1 else none
    let mergedLower := lowerAbsorbed.getD r.lower
    let upperAbsorbed := Std.Rco.upper <$> s.getContainingRco? r.upper
    let mergedUpper := upperAbsorbed.getD r.upper
    -- NOTE: we do not need to remove the lowerAbsorbed here if it is some, as it will get overwritten by the insert
    let r' := s.ranges[r.lower...=r.upper].foldl (fun set e ↦ set.erase e.1) s.ranges
    .mk <| r'.insert mergedLower mergedUpper

def insertMany (s : RangeSet α) (rs : List (Std.Rco α)) : RangeSet α :=
  rs.foldl RangeSet.insert s

def ofList (ranges : List (Std.Rco α)) : RangeSet α :=
  RangeSet.empty.insertMany ranges

instance [ToString α] : ToString (RangeSet α) where
  toString s := String.intercalate " " <| s.toList.map (fun rco ↦ s!"[{rco.lower}, {rco.upper})")

section Tests

-- inserting
#guard (ofList [3...<1]).toList == []
#guard (ofList [3...<3]).toList == []

#guard (ofList [3...<5]).toList == [3...<5]

#guard (ofList [3...<5, 5...<7]).toList == [3...<7]
#guard (ofList [5...<7, 3...<5]).toList == [3...<7]
#guard (ofList [3...<7, 1...<10]).toList == [1...<10]
#guard (ofList [3...<7, 5...<10]).toList == [3...<10]
#guard (ofList [10...<20, 30...<40, 50...<60, 25...<55]).toList == [10...<20, 25...<60]

-- membership
#guard 5 ∈ ofList [1...<3, 5...<7]
#guard 2 ∈ ofList [1...<3, 5...<7]
#guard 6 ∈ ofList [1...<3, 5...<7]
#guard 3 ∉ ofList [1...<3, 5...<7]
#guard 4 ∉ ofList [1...<3, 5...<7]
#guard 7 ∉ ofList [1...<3, 5...<7]

-- size
#guard (ofList [1...<3, 5...<7]).size == 4

end Tests

end RangeSet
