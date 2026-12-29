module

public import PrismProofs.SteinitzPrism.PackRows
public import PrismProofs.SteinitzPrism.PackFrac

@[expose] public section

namespace SteinitzPrism.Packing

structure Five (α : Type) where
  c : α
  b : α
  a : α
  l : α
  f : α

def Five.map {α β : Type} (f : α → β) (u : Five α) : Five β :=
  ⟨f u.c,f u.b,f u.a,f u.l,f u.f⟩

def Layout.codes (d : Layout) (v : Cells) : Five Code :=
  let tag := fun n => Code.mk n d.mass d.dim
  ⟨tag v.c,tag ((v.b:Int)-d.bias),tag v.a,tag v.l,tag v.f⟩

def full : Dim := ⟨23,27,5,5⟩
def biasFull := ((radix^24192-1)/(radix-1))*limit
def unpack (v : Five Code) : Cells :=
  ⟨v.c.num.toNat,(v.b.num + (biasFull:Int)).toNat,v.a.num.toNat,v.l.num.toNat,v.f.num.toNat⟩

def Dim.leB (u v : Dim) : Bool := u.p ≤ v.p && u.y ≤ v.y && u.x ≤ v.x && u.b ≤ v.b
def Fr.atDen (n : Nat) (u : Fr) : Code := u.liftTo full (n/u.den)
def Fr.allowed (n : Nat) (u : Fr) : Bool := u.dim.leB full && n%u.den == 0

def accept (n : Nat) (u : Five Fr) : Bool :=
  0 < n && u.c.allowed n && u.b.allowed n && u.a.allowed n && u.l.allowed n && u.f.allowed n
def sameFive (v w : Five Code) : Bool :=
  v.c.same w.c && v.b.same w.b && v.a.same w.a && v.l.same w.l && v.f.same w.f

def verifyRows (n : Nat) (u : Five Fr) : Bool :=
  let v := u.map (Fr.atDen n)
  let cells := unpack v
  accept n u && sameFive v (Layout.grid.codes cells) && Layout.grid.test true cells

def scanRows (n : Nat) (u : Five Fr) : Bool :=
  let v := u.map (Fr.atDen n)
  let cells := unpack v
  accept n u && sameFive v (Layout.grid.codes cells) && Layout.grid.scan true cells

theorem scanRows_eq (n : Nat) (u : Five Fr) : scanRows n u = verifyRows n u := by
  simp only [scanRows, verifyRows, Layout.scan_eq]

end SteinitzPrism.Packing
