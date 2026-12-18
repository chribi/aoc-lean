import LibAoc.Matrix

namespace LibAoc.Parse

def asSingleLine (input : Array String) : String :=
  String.join input.toList

def splitAtEmptyLines (input : Array String) : Array (Array String) :=
  let (current, result) := input.foldl (fun (c, r) s ↦
      if s = "" then (Array.empty, r.push c) else (c.push s, r))
      (Array.empty, Array.empty)
  result.push current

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

def asMatrix (input : Array String) : (h : Nat) × (w : Nat) × (Mat h w Char) :=
  let h := input.size
  if h = 0 then
    ⟨ 0, 0, Mat.empty ⟩
  else
    let d := (asSingleLine input).toList.toArray
    let w := d.size / h
    let hValid : ∀ (ij : Idx h w), ij.toFin < d.size := by
      intro ij
      have : h*w ≤ d.size := by apply Nat.mul_div_le
      omega
    ⟨ h, w, Mat.ofFn fun ij ↦ d[ij.toFin]'(hValid ij) ⟩

end LibAoc.Parse
