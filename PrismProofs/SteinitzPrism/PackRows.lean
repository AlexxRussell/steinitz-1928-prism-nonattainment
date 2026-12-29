module

public import PrismProofs.SteinitzPrism.PackCore

@[expose] public section

/-! Divide-and-conquer verification of the five columns. A signed
linear coefficient is stored with a fixed offset in each digit. -/
namespace SteinitzPrism.Packing

def limit : Nat := 2^164

structure Cells where
  c : Nat
  b : Nat
  a : Nat
  l : Nat
  f : Nat

namespace Cells
def lo (v : Cells) (r : Nat) : Cells :=
  ⟨v.c%r,v.b%r,v.a%r,v.l%r,v.f%r⟩
def hi (v : Cells) (r : Nat) : Cells :=
  ⟨v.c/r,v.b/r,v.a/r,v.l/r,v.f/r⟩
def delta (v : Cells) := (v.b - limit) + (limit - v.b)
def good (v : Cells) : Bool :=
  v.c ≤ limit && v.delta ≤ limit && v.a ≤ limit && v.l ≤ limit && v.f ≤ limit &&
  0 < v.a && 0 < v.l &&
  3*v.delta*v.delta*v.l+v.f*v.f*v.a < 12*v.c*v.a*v.l
def empty (v : Cells) : Bool :=
  v.c == 0 && v.b == limit && v.a == 0 && v.l == 0 && v.f == 0
end Cells

inductive Layout where
  | leaf
  | node (k : Dim) (l r : Layout)
namespace Layout
def mass : Layout → Nat
  | leaf => limit
  | node _ l r => l.mass + r.mass
def dim : Layout → Dim
  | leaf => origin
  | node k l r => l.dim.join (k.plus r.dim)
def bias : Layout → Nat
  | leaf => limit
  | node k l r => l.bias + radix^k.key*r.bias
def test : Layout → Bool → Cells → Bool
  | leaf, strict, u => u.good || (!strict && u.empty)
  | node k l r, strict, u =>
    let v := radix^k.key
    l.test strict (u.lo v) && r.test false (u.hi v)

def twice (a : Layout) (k : Dim) : Layout := node k a a
def thrice (a : Layout) (k : Dim) : Layout := node k a (a.twice k)
def six (a : Layout) (k : Dim) : Layout := (a.thrice k).twice (k.plus (k.plus k))
def seven (a : Layout) (k : Dim) : Layout := node k a (a.six k)
def p24 := ((leaf.six ep).twice ⟨6,0,0,0⟩).twice ⟨12,0,0,0⟩
def y28 := ((p24.seven ey).twice ⟨0,7,0,0⟩).twice ⟨0,14,0,0⟩
def x6 := y28.six ex
def grid := x6.six eb
end Layout
end SteinitzPrism.Packing
