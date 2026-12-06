namespace LibAoc.Parse

def asSingleLine (input : Array String) : String :=
  String.join input.toList

def words (s : String) : List String :=
  s.split Char.isWhitespace |>.toList |>.map (·.toString)

def getNats (s : String) : List Nat :=
  s.split (fun c ↦ !Char.isDigit c)
  |>.filterMap (fun s ↦ s.toNat?)
  |>.toList

#guard getNats "12-34,5#6ab7" = [12, 34, 5, 6, 7]

end LibAoc.Parse
