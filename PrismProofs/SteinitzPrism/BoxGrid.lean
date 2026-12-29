module

public import PrismProofs.SteinitzPrism.BoxFormula

@[expose] public section

namespace SteinitzPrism.Packing

structure Row where
  mu : Int
  aa : Int
  cc : Int
  bb : Int
  nu : Int
  eta : Int

structure Square where
  w : Row
  x : Row
  y : Row
  z : Row

inductive Arc where
  | lin (a b : Square)
  | quad (a b c : Square)
  | cubic (a b c d : Square)

structure Panel where
  xl : Int
  xh : Int
  yl : Int
  yh : Int
  left : Arc
  right : Arc

def Row.ok (u : Row) : Bool :=
  0 ≤ u.aa && 0 ≤ u.bb && 0 ≤ u.nu && u.cc*u.cc ≤ u.aa*u.bb
def Square.ok (u : Square) : Bool := u.w.ok && u.x.ok && u.y.ok && u.z.ok
def Arc.ok : Arc → Bool
  | .lin a b => a.ok && b.ok
  | .quad a b c => a.ok && b.ok && c.ok
  | .cubic a b c d => a.ok && b.ok && c.ok && d.ok
def Panel.ok (p : Panel) : Bool := p.left.ok && p.right.ok

variable {α : Type} [Add α] [Sub α] [Mul α] [Scalars α]

def Row.control (u : Row) : Control α :=
  ⟨frac u.mu 10000,frac u.aa 10000,frac u.cc 10000,frac u.bb 10000,
   frac u.nu 10000,frac u.eta 10000,sqr (frac u.eta 10000)⟩

def mix (t a b : α) := a+(b-a)*t
def blend (t : α) (a b : Control α) : Control α :=
  ⟨mix t a.mu b.mu,mix t a.aa b.aa,mix t a.cc b.cc,mix t a.bb b.bb,
   mix t a.nu b.nu,mix t a.eta b.eta,mix t a.eta2 b.eta2⟩

def Square.atBox (u : Square) (w : Box α) : Control α :=
  blend w.x (blend w.B u.w.control u.x.control) (blend w.B u.y.control u.z.control)

def blend3 (t : α) (a b c : Control α) := blend t (blend t a b) (blend t b c)
def Arc.atBox (u : Arc) (w : Box α) : Control α :=
  match u with
  | .lin a b => blend w.y (a.atBox w) (b.atBox w)
  | .quad a b c => blend3 w.y (a.atBox w) (b.atBox w) (c.atBox w)
  | .cubic a b c d =>
    blend w.y (blend3 w.y (a.atBox w) (b.atBox w) (c.atBox w))
      (blend3 w.y (b.atBox w) (c.atBox w) (d.atBox w))

def Panel.atBox (u : Panel) (w : Box α) : Control α :=
  blend w.p (u.left.atBox w) (u.right.atBox w)

def units : Box Fr := ⟨Fr.unit ep,Fr.unit ey,Fr.unit ex,Fr.unit eb⟩
def Panel.input (u : Panel) : Box Fr :=
  ⟨Fr.unit ep,Fr.axis ey u.yl u.yh 2,Fr.axis ex u.xl u.xh 16,Fr.axis eb 0 1 3⟩
def Panel.coeffs (u : Panel) (L r : Fr) : Five Fr :=
  u.input.result L r (u.atBox units)

def cm (a b : Nat) := a*(b/Nat.gcd a b)
def denom (u : Five Fr) := cm (cm u.c.den u.b.den) (cm u.a.den (cm u.l.den u.f.den))
def Panel.test (u : Panel) (L r : Fr) : Bool :=
  let v := u.coeffs L r
  verifyRows (denom v) v

def check6 (u : Panel) := u.test (Fr.rat 20059 10000) (Fr.rat 1 1)
def check7 (u : Panel) := u.test (Fr.rat 7 3) (Fr.rat 19 20)

def Panel.scan (u : Panel) (L r : Fr) : Bool :=
  let v := u.coeffs L r
  scanRows (denom v) v
def scan6 (u : Panel) := u.scan (Fr.rat 20059 10000) (Fr.rat 1 1)
def scan7 (u : Panel) := u.scan (Fr.rat 7 3) (Fr.rat 19 20)

theorem check6_of_scan {u : Panel} (h : scan6 u = true) : check6 u = true :=
  (scanRows_eq _ _).symm.trans h
theorem check7_of_scan {u : Panel} (h : scan7 u = true) : check7 u = true :=
  (scanRows_eq _ _).symm.trans h

end SteinitzPrism.Packing
