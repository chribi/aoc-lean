import LibAoc.Matrix
import Std.Data.HashMap
import Mathlib.Data.Rat.Init

structure LinEq where
  lhs : List (String × ℚ)
  rhs : Rat

abbrev SysLinEq := List LinEq

namespace SysLinEq

def vars (sle : SysLinEq) : List String :=
  sle.flatMap (fun eq ↦ eq.lhs.map Prod.fst) |>.eraseDups

def varsLookup (sle : SysLinEq) : (n : Nat) × Std.HashMap String (Fin n) :=
  let vars := (vars sle).toArray
  let n := vars.size
  let init : Std.HashMap String (Fin n) := {}
  ⟨n, Fin.foldl n (fun m i ↦ m.insert vars[i] i) init⟩

def toCoefficients (lhs : List (String × ℚ)) (vlookup : Std.HashMap String (Fin n)) : Vector ℚ n :=
  lhs.foldl (fun v c ↦
      match vlookup.get? c.1 with
      | some i => v.set i c.2
      | none => v) (Vector.replicate n 0)

def solve? (sle : SysLinEq) : Option (Std.HashMap String ℚ) :=
  let v := sle.varsLookup
  let sle : Vector LinEq (sle.length) := ⟨sle.toArray, by simp⟩
  let b := sle.map LinEq.rhs
  let a := Mat.ofRows (sle.map (fun le ↦ toCoefficients le.lhs v.snd))
  match Mat.solve? a b with
  | some x => v.2.map (fun _ i ↦ x[i])
  | none => none

end SysLinEq

