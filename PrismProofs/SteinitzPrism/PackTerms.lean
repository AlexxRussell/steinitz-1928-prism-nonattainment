module

public import PrismProofs.SteinitzPrism.PackCore
public import PrismProofs.SteinitzPrism.PackInject

@[expose] public section

namespace SteinitzPrism.Packing
noncomputable section

structure Pt where
  p : ℝ
  y : ℝ
  x : ℝ
  b : ℝ

namespace Dim
def ev (k : Dim) (t : Pt) := t.p^k.p * t.y^k.y * t.x^k.x * t.b^k.b
def below (i j : Dim) : Prop :=
  i.p ≤ j.p ∧ i.y ≤ j.y ∧ i.x ≤ j.x ∧ i.b ≤ j.b

theorem ev_plus (u v : Dim) (t : Pt) :
    (u.plus v).ev t = u.ev t * v.ev t := by
  simp only [ev, plus, pow_add]
  ring

theorem key_plus (u v : Dim) : (u.plus v).key = u.key+v.key := by
  simp only [key,plus]
  omega

theorem below_refl (u : Dim) : u.below u := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩

theorem below_mono {i j u v : Dim} (h : i.below u) (g : j.below v) :
    (i.plus j).below (u.plus v) := by
  simp only [below,plus] at *
  omega

theorem below_join {i u v : Dim} (h : i.below u ∨ i.below v) :
    i.below (u.join v) := by
  simp only [below,join] at *
  omega

theorem key_le {i u : Dim} (h : i.below u) : i.key ≤ u.key := by
  simp only [below,key] at *
  omega

def decode (k : ℕ) : Dim := ⟨k%24,k/24%28,k/24/28%6,k/24/28/6⟩

theorem decode_key {i u : Dim} (h : i.below u) (g : u.fits = true) :
    decode i.key = i := by
  simp [below,fits] at h g
  cases i
  simp only [decode,key,Dim.mk.injEq]
  simp only at h
  omega
end Dim

structure Term where
  k : Dim
  z : ℤ

namespace Term
def num (m : Term) := m.z * (radix:ℤ)^m.k.key
def real (t : Pt) (m : Term) := (m.z:ℝ)*m.k.ev t
def mult (a b : Term) : Term := ⟨a.k.plus b.k,a.z*b.z⟩

theorem num_mult (a b : Term) : num (mult a b) = num a*num b := by
  simp only [num,mult,Dim.key_plus,pow_add]
  ring

theorem real_mult (a b : Term) (t : Pt) : real t (mult a b) = real t a * real t b := by
  simp only [real,mult,Dim.ev_plus,Int.cast_mul]
  ring

theorem abs_mult (a b : Term) : |(mult a b).z| = |a.z| * |b.z| := abs_mul _ _
end Term

def Rep (t : Pt) (x : ℝ) (c : Code) : Prop :=
  ∃ L : List Term, (∀ a ∈ L, a.k.below c.dim) ∧ valZ L Term.num = c.num ∧
    valZ L (fun a => |a.z|) ≤ (c.mass:ℤ) ∧ valR L (Term.real t) = x

namespace Rep
variable {t : Pt} {x y : ℝ} {u v : Code}

theorem mono (t : Pt) (k : Dim) (z : ℤ) :
    Rep t ((z:ℝ)*k.ev t) (Code.mono z k) := by
  refine ⟨[⟨k,z⟩],?_,?_,?_,?_⟩
  · simp [Code.mono,Dim.below]
  · simp [valZ,Term.num,Code.mono]
  · simp [valZ,Code.mono]
  · simp [valR,Term.real]

theorem add (h : Rep t x u) (g : Rep t y v) : Rep t (x+y) (u.add v) := by
  obtain ⟨a,ha,na,ma,ra⟩ := h
  obtain ⟨b,hb,nb,mb,rb⟩ := g
  refine ⟨a++b,?_,?_,?_,?_⟩
  · intro i hi
    exact Dim.below_join ((List.mem_append.mp hi).imp (ha i) (hb i))
  · simpa [valZ,Code.add,na,nb] using congrArg₂ (· + ·) na nb
  · simpa [valZ,Code.add] using add_le_add ma mb
  · simpa [valR] using congrArg₂ (· + ·) ra rb

private theorem factor {α : Type} [CommSemiring α] (f : Term → α)
    (hf : ∀ i j, f (i.mult j) = f i * f j) (a b : List Term) :
    ((a.flatMap fun i => b.map i.mult).map f).sum = (a.map f).sum * (b.map f).sum := by
  induction a with
  | nil => simp
  | cons i l ih =>
    have aux : ((b.map i.mult).map f).sum = f i*(b.map f).sum := by
      clear ih
      induction b with
      | nil => simp
      | cons j b hb => simp only [List.map_cons,List.sum_cons,hf,hb,mul_add]
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      ih,aux,add_mul]

theorem mul (h : Rep t x u) (g : Rep t y v) : Rep t (x*y) (u.mul v) := by
  obtain ⟨a,ha,na,ma,ra⟩ := h
  obtain ⟨b,hb,nb,mb,rb⟩ := g
  refine ⟨a.flatMap fun i => b.map i.mult,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,hij⟩ := List.mem_flatMap.mp hi
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hij
    exact Dim.below_mono (ha j hj) (hb k hk)
  · unfold valZ
    rw [factor _ Term.num_mult]
    exact congrArg₂ (· * ·) na nb
  · unfold valZ
    rw [factor _ Term.abs_mult]
    have h0 : 0 ≤ valZ b (fun z => |z.z|) :=
      (abs_nonneg _).trans (integral_bound b Term.z (fun z => |z.z|) (fun _ _ => le_rfl))
    simpa [Code.mul,valZ] using mul_le_mul ma mb h0 (Int.natCast_nonneg _)
  · unfold valR
    rw [factor _ (fun i j => Term.real_mult i j t)]
    exact congrArg₂ (· * ·) ra rb

end Rep
end
end SteinitzPrism.Packing
