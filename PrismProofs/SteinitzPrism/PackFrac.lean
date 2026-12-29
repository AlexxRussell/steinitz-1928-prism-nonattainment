module

public import PrismProofs.SteinitzPrism.PackCore

@[expose] public section

/-! A rational polynomial at four projective coordinates. Its implicit
denominator is den times the product of (1 + tᵢ) to the degrees dim. -/
namespace SteinitzPrism.Packing

def Dim.times (u : Dim) (n : Nat) : Dim := ⟨u.p*n,u.y*n,u.x*n,u.b*n⟩
def bin (k : Dim) (n : Nat) : Code :=
  ⟨Int.ofNat ((1+radix^k.key)^n),2^n,k.times n⟩
def pad (k : Dim) : Code :=
  ((bin ep k.p).mul (bin ey k.y)).mul ((bin ex k.x).mul (bin eb k.b))

structure Fr where
  val : Code
  den : Nat

namespace Fr
def dim (u : Fr) : Dim := u.val.dim
def liftTo (u : Fr) (d : Dim) (a : Nat) : Code :=
  (u.val.mul (pad (d.diff u.dim))).scale (Int.ofNat a)
def add (u v : Fr) : Fr :=
  let d := u.dim.join v.dim
  let g := Nat.gcd u.den v.den
  let a := v.den / g
  let b := u.den / g
  ⟨(u.liftTo d a).add (v.liftTo d b), u.den*a⟩
def neg (u : Fr) : Fr := ⟨u.val.scale (-1),u.den⟩
def sub (u v : Fr) : Fr := add u v.neg
def mul (u v : Fr) : Fr := ⟨u.val.mul v.val,u.den*v.den⟩
def rat (z : Int) (n : Nat) : Fr := ⟨Code.mono z origin,n⟩
def axis (k : Dim) (z w : Int) (n : Nat) : Fr :=
  ⟨(Code.mono z origin).add (Code.mono w k),n⟩
def unit (k : Dim) : Fr := axis k 0 1 1
end Fr
end SteinitzPrism.Packing
