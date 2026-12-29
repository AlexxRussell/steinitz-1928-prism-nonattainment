module

public import PrismProofs.SteinitzPrism.PackFive

@[expose] public section

/-! Cleared quadratic identity on the stereographic chart.
The formula is polymorphic so the integer evaluation can be linked
to the real inequality without quoting or parsing expressions. -/
namespace SteinitzPrism.Packing

class Scalars (α : Type) where
  rat : (z : Int) → (d : Nat) → [NeZero d] → α

def frac {α : Type} [Scalars α] (z : Int) (d : Nat) [NeZero d] : α := Scalars.rat z d
def whole {α : Type} [Scalars α] (z : Int) : α := frac z 1

instance : Scalars Fr := ⟨fun z d _ => Fr.rat z d⟩
instance : Add Fr := ⟨Fr.add⟩
instance : Mul Fr := ⟨Fr.mul⟩
instance : Neg Fr := ⟨Fr.neg⟩
instance : Sub Fr := ⟨Fr.sub⟩

structure Control (α : Type) where
  mu : α
  aa : α
  cc : α
  bb : α
  nu : α
  eta : α
  eta2 : α

structure Quad (α : Type) where
  c : α
  b : α
  a : α
  l : α

structure Box (α : Type) where
  p : α
  y : α
  x : α
  B : α

variable {α : Type} [Add α] [Sub α] [Mul α] [Neg α] [Scalars α]

instance : Add (Quad α) := ⟨fun u v => ⟨u.c+v.c,u.b+v.b,u.a+v.a,u.l+v.l⟩⟩
instance : Sub (Quad α) := ⟨fun u v => ⟨u.c-v.c,u.b-v.b,u.a-v.a,u.l-v.l⟩⟩

def Quad.byR (u : Quad α) (s : α) : Quad α := ⟨u.c*s,u.b*s,u.a*s,u.l*s⟩
def Quad.sq (z a : α) : Quad α := ⟨z*z,whole 2*z*a,a*a,a*a⟩
def sqr (a : α) : α := a*a

namespace Box
variable (w : Box α)

def q : α := (whole 1-w.p)*w.y
def a : α := whole 1+(sqr w.q-sqr w.p)*frac 1 3
def M : α := (w.a+whole 2)*frac 1 6
def S : α := whole 1+sqr w.p*frac 1 3
def H : α := whole 1-w.B
def ap : α := w.a+frac 2 3*w.p
def am : α := w.a-frac 2 3*w.p
def bp : α := whole 2-w.a+frac 2 3*w.q
def bm : α := whole 2-w.a-frac 2 3*w.q
def lp (r : α) : α := r*(sqr (whole 1+w.q)-frac 25 22*sqr w.q)*frac 1 12
def lm (r : α) : α := r*(sqr (whole 1-w.q)-frac 25 22*sqr w.q)*frac 1 12
def Ap : α := w.ap*(sqr (whole 1-w.p*frac 1 3)+sqr w.q*frac 1 3)*frac 1 8
def Am : α := w.am*(sqr (whole 1+w.p*frac 1 3)+sqr w.q*frac 1 3)*frac 1 8
def D : α := whole 1+w.p+(whole 1-w.p)*sqr w.y*frac 1 3
def Gm : α := whole 1+w.p*frac 1 3+(whole 1-w.p)*sqr w.y*frac 1 3
def G : α := w.ap*w.Gm
def E : α := sqr w.G*w.bp*w.bm
def R : α := w.p*(whole 1+w.p+(whole 1-w.p)*sqr w.y)*frac 1 3
def j : α := frac 2 3*w.p*w.y
def d0 : α := sqr (w.D*(whole 1-w.x))-sqr w.R
def d : Quad α := ⟨w.d0,whole 2*w.R*w.y,-sqr w.y,whole 0⟩
def h : Quad α := w.d.byR w.H
def top : Quad α := Quad.sq (w.R+w.D) (-w.y)
def bot : Quad α := Quad.sq (w.R-w.D) (-w.y)
def pos : Quad α := Quad.sq (-w.p*w.G) ((whole 1+w.q)*w.D+w.p*w.j)
def neg : Quad α := Quad.sq (-w.p*w.G) ((w.q-whole 1)*w.D+w.p*w.j)
def uu : Quad α := Quad.sq (whole 0) w.D
def ww : Quad α := Quad.sq w.G (-w.j)
def vv : Quad α := ⟨whole 0,w.G*w.D,-w.D*w.j,-w.D*w.j⟩
def n1 : Quad α := w.pos.byR (sqr w.G*w.bm)
def n2 : Quad α := w.neg.byR (sqr w.G*w.bp)
def n3 : Quad α := w.top.byR (w.E*w.ap)
def n4 : Quad α := w.bot.byR (w.E*w.am)
def f1 : α := (whole 1+sqr w.p)*frac 1 3-sqr w.q*frac 1 9
def f2 : α := (whole 1+sqr w.q)*frac 1 3-sqr w.p*frac 1 9

def t11 : Quad α :=
  (w.uu+w.h.byR (whole 2*w.f1)).byR w.E -
    (w.n1.byR (sqr (whole 1-w.q*frac 1 3)+sqr w.p*frac 1 3) +
     w.n2.byR (sqr (whole 1+w.q*frac 1 3)+sqr w.p*frac 1 3) +
     w.n3.byR (sqr (whole 1+w.p)*frac 1 3+sqr w.q*frac 1 9) +
     w.n4.byR (sqr (whole 1-w.p)*frac 1 3+sqr w.q*frac 1 9)).byR (frac 1 4)

def t22 : Quad α :=
  (w.ww+w.h.byR (whole 2*w.f2)).byR w.E -
    (w.n1.byR (sqr (whole 1+w.q)*frac 1 3+sqr w.p*frac 1 9) +
     w.n2.byR (sqr (whole 1-w.q)*frac 1 3+sqr w.p*frac 1 9) +
     w.n3.byR (sqr (whole 1-w.p*frac 1 3)+sqr w.q*frac 1 3) +
     w.n4.byR (sqr (whole 1+w.p*frac 1 3)+sqr w.q*frac 1 3)).byR (frac 1 4)

def off : Quad α :=
  w.vv.byR (whole 2*w.E) +
    (w.h.byR w.E-(w.n1+w.n2+w.n3+w.n4).byR (frac 1 4)).byR (frac 8 9*w.p*w.q)

def X : α := w.B+w.H*w.x
def I1 : α := w.X+w.B*w.a*frac 1 2
def I2 : α := sqr w.X-w.B*w.M+sqr w.B*w.a*frac 1 2
def Aplus : α := sqr w.ap
def Aminus : α := (whole 1-sqr w.p)*sqr w.Gm
def k4 : α := frac 1 5+whole 2*w.B
def K (L r : α) : α :=
  L*w.M+(frac 33 20+frac 11 4*w.B)*w.I1+(frac 33 20+whole 3*w.B)*w.I2 -
  frac 57 100*(w.H*w.a*frac 1 2-w.M)-w.k4*w.H*w.a -
  w.S*(whole 2*w.f2-w.Ap-w.Am-w.bp*w.lp r-w.bm*w.lm r)
def K0 (L r : α) : α :=
  w.G*(sqr w.D*w.K L r-frac 57 100*w.H*sqr w.R) +
  w.k4*w.H*w.D*((w.Aplus+w.Aminus)*(whole 1-w.x)*w.D+(w.Aplus-w.Aminus)*w.R)*frac 1 2
def k : α := w.k4*w.D*(w.Aplus-w.Aminus)*frac 25 57
def sh : Quad α :=
  ⟨whole 0,(w.k-whole 2*w.R*w.G)*w.y,w.G*sqr w.y,whole 0⟩
def sh2 : Quad α := w.sh+⟨whole 0,w.k*w.y,whole 0,whole 0⟩
def penalty (c : Control α) : Quad α :=
  w.sh2.byR (w.G*w.d0)+⟨whole 0,whole 0,sqr (w.k*w.y),whole 0⟩ +
    w.sh.byR (whole 2*c.eta*sqr w.D*w.G) +
    ⟨c.eta2*sqr (sqr w.D)*sqr w.G,whole 0,whole 0,whole 0⟩
def core (L r : α) (c : Control α) : Quad α :=
  w.h.byR (w.G*w.bp*w.bm*w.K0 L r) -
    (w.penalty c).byR (frac 57 100*sqr w.H*w.bp*w.bm)
def other (r : α) : Quad α :=
  w.top.byR (w.E*w.Ap)+w.bot.byR (w.E*w.Am)+
  w.n1.byR (w.lp r)+w.n2.byR (w.lm r)-w.ww.byR (w.E*frac 1 2)
def constraint : Quad α :=
  (⟨sqr w.D*sqr w.x,whole 0,whole 0,sqr w.y⟩ : Quad α) - w.d.byR w.B
def mainQ (r : α) (c : Control α) : Quad α :=
  (w.other r).byR w.S + w.constraint.byR (c.mu*w.E) -
    w.t11.byR c.aa - w.off.byR c.cc - w.t22.byR c.bb + w.h.byR (frac 4 9*c.nu*w.E)
def root (c : Control α) : α := (whole 1+c.nu)*sqr w.D*w.D*w.E*w.G
def result (L r : α) (c : Control α) : Five α :=
  let z := w.core L r c + (w.mainQ r c).byR (sqr w.D)
  ⟨z.c,z.b,z.a,z.l,w.root c⟩

end Box
end SteinitzPrism.Packing
