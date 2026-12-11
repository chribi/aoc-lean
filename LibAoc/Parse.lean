namespace LibAoc.Parse

def asSingleLine (input : Array String) : String :=
  String.join input.toList

def words (s : String) : List String :=
  s.split Char.isWhitespace |>.toList |>.map (·.toString)

def getNats (s : String) : List Nat :=
  s.split (fun c ↦ !Char.isDigit c)
  |>.filterMap (fun s ↦ s.toNat?)
  |>.toList

def getInts (s : String) : List Int :=
  s.split (fun c ↦ !Char.isDigit c ∧ c ≠ '-')
  |>.filterMap (fun s ↦ s.toInt?)
  |>.toList


#guard getNats "12-34,5#6ab7" = [12, 34, 5, 6, 7]
#guard getInts "+12,-34,-1,+23,5" = [12, -34, -1, 23, 5]

end LibAoc.Parse
