module

public import PrismProofs.SteinitzPrism.PackFrac
public import PrismProofs.SteinitzPrism.PackUnique

@[expose] public section

namespace SteinitzPrism.Packing
noncomputable section

def Pt.shift (t : Pt) : Pt := ⟨1+t.p,1+t.y,1+t.x,1+t.b⟩

theorem Rep.binomial (t : Pt) (k : Dim) (n : ℕ) :
    Rep t ((1+k.ev t)^n) (bin k n) := by
  have h : Rep t (1+k.ev t) ((Code.mono 1 origin).add (Code.mono 1 k)) := by
    simpa [Dim.ev,origin] using (Rep.mono t origin 1).add (Rep.mono t k 1)
  induction n with
  | zero =>
    simpa [bin,Dim.times,Code.mono,origin,Dim.ev,Dim.key] using Rep.mono t origin 1
  | succ n ih =>
    rw [pow_succ]
    convert ih.mul h using 1
    simp [bin,Code.mul,Code.mono,Code.add,Dim.plus,Dim.join,origin,Dim.times,pow_succ,Nat.mul_succ,Dim.key]

theorem Rep.padding (t : Pt) (d : Dim) : Rep t (d.ev t.shift) (pad d) := by
  have h := ((binomial t ep d.p).mul (binomial t ey d.y)).mul
    ((binomial t ex d.x).mul (binomial t eb d.b))
  simpa [pad,Pt.shift,Dim.ev,ep,ey,ex,eb,mul_assoc] using h

theorem pad_dim (d : Dim) : (pad d).dim = d := by
  simp [pad,bin,Code.mul,Dim.times,Dim.plus,ep,ey,ex,eb]

theorem Dim.add_diff {d u : Dim} (h : u.below d) : u.plus (d.diff u) = d := by
  cases d
  simp [plus,diff,below] at *
  omega

def Valid (t : Pt) (x : ℝ) (u : Fr) : Prop :=
  0 < u.den ∧ Rep t (x*(u.den:ℝ)*u.dim.ev t.shift) u.val

namespace Valid
variable {t : Pt} {x y : ℝ} {u v : Fr}

theorem liftTo (h : Valid t x u) (d : Dim) (a : ℕ) (hsub : u.dim.below d) :
    Rep t (x*((u.den*a:ℕ):ℝ)*d.ev t.shift) (u.liftTo d a) := by
  have hh := (h.2.mul (Rep.padding t (d.diff u.dim))).scale (a:ℤ)
  rw [← Dim.add_diff hsub, Dim.ev_plus]
  convert hh using 1
  · push_cast
    ring
  · rw [Dim.add_diff hsub]
    rfl

theorem dim_lift (u : Fr) (d : Dim) (a : ℕ) (hsub : u.dim.below d) :
    (u.liftTo d a).dim = d := by
  simp only [Fr.liftTo,Code.scale,Code.mul,pad_dim]
  exact Dim.add_diff hsub

theorem mul (h : Valid t x u) (g : Valid t y v) : Valid t (x*y) (u.mul v) := by
  refine ⟨Nat.mul_pos h.1 g.1,?_⟩
  change Rep t (x*y*((u.den*v.den:ℕ):ℝ)*(u.dim.plus v.dim).ev t.shift) (u.val.mul v.val)
  rw [Nat.cast_mul,Dim.ev_plus]
  convert h.2.mul g.2 using 1
  ring

theorem neg (h : Valid t x u) : Valid t (-x) u.neg := by
  refine ⟨h.1,?_⟩
  simpa [Fr.neg,Fr.dim,Code.scale] using h.2.scale (-1)

theorem rat (t : Pt) (z : ℤ) {n : ℕ} (hn : 0 < n) :
    Valid t ((z:ℝ)/(n:ℝ)) (Fr.rat z n) := by
  refine ⟨hn,?_⟩
  have hh : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa [Fr.rat,Fr.dim,Code.mono,origin,Dim.ev,div_mul_cancel₀ _ hh] using Rep.mono t origin z

end Valid
end
end SteinitzPrism.Packing
