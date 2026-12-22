import Batteries.Data.UnionFind

open Batteries

-- sized UnionFind: Wrap UnionFind structure from Batteries and add explicit size,
-- this makes usage nicer
structure SUnionFind (size : Nat) where
  uf : UnionFind
  size_eq : size = uf.size

namespace SUnionFind

def empty : SUnionFind 0 := ⟨ UnionFind.empty, rfl ⟩
def mkEmpty (c : Nat) : SUnionFind 0 := ⟨ UnionFind.mkEmpty c, rfl ⟩

abbrev size (_: SUnionFind s) : Nat := s

def cast (h : n = m) (self : SUnionFind n) : SUnionFind m :=
  ⟨ self.uf, h ▸ self.size_eq ⟩

def push (self : SUnionFind n) : SUnionFind (n + 1) where
  uf := self.uf.push
  size_eq := by
    simp [UnionFind.size]
    exact self.size_eq

def pushMany (self : SUnionFind n) (m : Nat) : SUnionFind (n + m) :=
  match m with
  | 0 => self
  | m' + 1 => (self.pushMany m').push

def init (s : Nat) : SUnionFind s
  := SUnionFind.mkEmpty s |>.pushMany s |>.cast (Nat.zero_add s)

def union (self : SUnionFind s) (x y : Fin s) : SUnionFind s where
  uf := self.uf.unionN x y self.size_eq
  size_eq := by
    obtain ⟨uf, rfl⟩ := self
    simp [UnionFind.unionN, UnionFind.union, UnionFind.size]

def find (self : SUnionFind s) (x : Fin s) : SUnionFind s × Fin s :=
  let ⟨ uf', ⟨root, sizes_eq⟩⟩ := self.uf.find (x.cast self.size_eq)
  have uf'_size_eq : s = uf'.size := self.size_eq.trans sizes_eq.symm
  (⟨uf', uf'_size_eq⟩, root.cast uf'_size_eq.symm)

def root (self : SUnionFind s) (x : Fin s) : Fin s :=
  self.uf.rootN x self.size_eq

def checkEquiv (self : SUnionFind s) (x y : Fin s) : SUnionFind s × Bool :=
  match self.find x with
  | (s', rx) =>
    match s'.find y with
      | (s'', ry) => (s'', rx == ry)

end SUnionFind
