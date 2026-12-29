module


@[expose] public section

/-! Kernel arithmetic for quadrivariate polynomials. -/
namespace SteinitzPrism.Packing

structure Dim where
  p : Nat
  y : Nat
  x : Nat
  b : Nat

def origin : Dim := ⟨0,0,0,0⟩
def ep : Dim := ⟨1,0,0,0⟩
def ey : Dim := ⟨0,1,0,0⟩
def ex : Dim := ⟨0,0,1,0⟩
def eb : Dim := ⟨0,0,0,1⟩

namespace Dim
def key (u : Dim) := u.p+24*(u.y+28*(u.x+6*u.b))
def join (u v : Dim) : Dim :=
  ⟨max u.p v.p, max u.y v.y, max u.x v.x, max u.b v.b⟩
def plus (u v : Dim) : Dim := ⟨u.p+v.p,u.y+v.y,u.x+v.x,u.b+v.b⟩
def diff (u v : Dim) : Dim := ⟨u.p-v.p,u.y-v.y,u.x-v.x,u.b-v.b⟩
def fits (u : Dim) : Bool := u.p < 24 && u.y < 28 && u.x < 6
end Dim

def radix : Nat := 2^192

structure Code where
  num : Int
  mass : Nat
  dim : Dim

namespace Code
def mono (z : Int) (k : Dim) : Code :=
  ⟨z * Int.ofNat (radix^k.key), z.natAbs, k⟩
def add (u v : Code) : Code := ⟨u.num + v.num, u.mass + v.mass, u.dim.join v.dim⟩
def mul (u v : Code) : Code := ⟨u.num * v.num, u.mass * v.mass, u.dim.plus v.dim⟩
def scale (n : Int) (u : Code) : Code := ⟨n*u.num, n.natAbs*u.mass, u.dim⟩
def same (u v : Code) : Bool :=
  u.dim.fits && v.dim.fits && u.mass + v.mass < radix && u.num == v.num
end Code
end SteinitzPrism.Packing
