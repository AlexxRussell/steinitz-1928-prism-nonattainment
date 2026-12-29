module

public import PrismProofs.SteinitzPrism.PackPad

@[expose] public section

namespace SteinitzPrism.Packing
noncomputable section

theorem den_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < a * (b / Nat.gcd a b) :=
  Nat.mul_pos ha (Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b))
    (Nat.gcd_pos_of_pos_left b ha))

theorem den_comm (a b : ℕ) : a*(b/Nat.gcd a b) = b*(a/Nat.gcd a b) := by
  rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right a b),
    ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left a b), Nat.mul_comm a b]

namespace Valid
variable {t : Pt} {x y : ℝ} {u v : Fr}

theorem add (h : Valid t x u) (g : Valid t y v) : Valid t (x+y) (u.add v) := by
  let d := u.dim.join v.dim
  have hu : u.dim.below d := Dim.below_join (Or.inl u.dim.below_refl)
  have hv : v.dim.below d := Dim.below_join (Or.inr v.dim.below_refl)
  have hd : (u.add v).dim = d := by
    change ((u.liftTo d _).dim.join (v.liftTo d _).dim) = d
    rw [dim_lift u d _ hu, dim_lift v d _ hv]
    simp [Dim.join]
  refine ⟨den_pos h.1 g.1,?_⟩
  rw [hd, add_mul, add_mul]
  apply Rep.add (h.liftTo d _ hu)
  rw [show (u.add v).den = v.den * (u.den/Nat.gcd u.den v.den) from den_comm u.den v.den]
  exact g.liftTo d _ hv

theorem sub (h : Valid t x u) (g : Valid t y v) : Valid t (x-y) (u.sub v) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem axis (k : Dim) (s : ℝ) (hs : 0 ≤ s)
    (he : k.ev t = s) (he' : k.ev t.shift = 1+s)
    (z w : ℤ) {n : ℕ} (hn : 0 < n) :
    Valid t (((z:ℝ)+(w:ℝ)*s)/((n:ℝ)*(1+s))) (Fr.axis k z w n) := by
  have hd : (Fr.axis k z w n).dim = k := by
    simp [Fr.axis,Fr.dim,Code.add,Code.mono,Dim.join,origin]
  have h0 : (n:ℝ)*(1+s) ≠ 0 := by positivity
  refine ⟨hn,?_⟩
  rw [hd,he', mul_assoc,show (Fr.axis k z w n).den = n by rfl,div_mul_cancel₀ _ h0]
  have h := (Rep.mono t origin z).add (Rep.mono t k w)
  rw [he, show origin.ev t = 1 by simp [origin,Dim.ev], mul_one] at h
  exact h

end Valid
end
end SteinitzPrism.Packing
