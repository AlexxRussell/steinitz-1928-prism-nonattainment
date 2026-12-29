module

public import PrismProofs.SteinitzPrism.BoxLift

@[expose] public section

namespace SteinitzPrism.Packing
noncomputable section

def Control.Good (c : Control ℝ) : Prop :=
  0 ≤ c.nu ∧
  (∀ p t r : ℝ, 0 ≤ p → 0 ≤ r → t^2 ≤ 36*p*r →
    0 ≤ c.aa*p+c.cc*t/3+c.bb*r) ∧
  (∀ y : ℝ, 0 ≤ y^2+2*c.eta*y+c.eta2)

theorem positive_pair {a b c p t r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c^2 ≤ a*b)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (ht : t^2 ≤ 36*p*r) : 0 ≤ a*p+c*t/3+b*r := by
  have h0 := mul_le_mul hc ht (sq_nonneg _) (mul_nonneg ha hb)
  have h : (c*t/3)^2 ≤ (a*p+b*r)^2 := by linarith only [h0,sq_nonneg (a*p-b*r)]
  have h1 : 0 ≤ a*p+b*r := by positivity
  have h2 : -(a*p+b*r) ≤ c*t/3 := (sq_le_sq₀ (abs_nonneg _) h1 |>.mp
    (by simpa only [sq_abs] using h) |> abs_le.mp).1
  linarith only [h2]

theorem Row.good {u : Row} (h : u.ok = true) : (u.control : Control ℝ).Good := by
  simp only [Row.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,hn⟩,hc⟩ := h
  simp only [Control.Good,Row.control,frac_real,sqr]
  have he : (u.cc:ℝ)*(u.cc:ℝ) ≤ (u.aa:ℝ)*(u.bb:ℝ) := by exact_mod_cast hc
  have ha' : (0:ℝ) ≤ u.aa := by exact_mod_cast ha
  have hb' : (0:ℝ) ≤ u.bb := by exact_mod_cast hb
  have hn' : (0:ℝ) ≤ u.nu := by exact_mod_cast hn
  norm_num
  refine ⟨?_,?_,?_⟩
  · positivity
  · intro p t r hp hr ht
    exact positive_pair (by positivity) (by positivity) (by linarith only [he]) hp hr ht
  · intro y
    linarith only [sq_nonneg (y+u.eta/10000 : ℝ)]

theorem Control.Good.blend {a b : Control ℝ} {t : ℝ} (ha : a.Good) (hb : b.Good)
    (h : 0 ≤ t ∧ t ≤ 1) : (Packing.blend t a b).Good := by
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr h.2
  simp only [Good,Packing.blend,mix]
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_nonneg h1 ha.1,mul_nonneg h.1 hb.1]
  · intro p v r hp hr hv
    linarith only [mul_nonneg h1 (ha.2.1 p v r hp hr hv),mul_nonneg h.1 (hb.2.1 p v r hp hr hv)]
  · intro y
    linarith only [mul_nonneg h1 (ha.2.2 y),mul_nonneg h.1 (hb.2.2 y)]

def Box.Unit (w : Box ℝ) :=
  (0 ≤ w.p ∧ w.p ≤ 1) ∧ (0 ≤ w.y ∧ w.y ≤ 1) ∧
  (0 ≤ w.x ∧ w.x ≤ 1) ∧ (0 ≤ w.B ∧ w.B ≤ 1)

theorem Square.good {u : Square} {w : Box ℝ} (h : u.ok = true) (hw : w.Unit) :
    (u.atBox w).Good := by
  simp only [Square.ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := h
  exact ((Row.good ha).blend (Row.good hb) hw.2.2.2).blend
    ((Row.good hc).blend (Row.good hd) hw.2.2.2) hw.2.2.1

theorem Control.Good.blend3 {a b c : Control ℝ} {t : ℝ} (ha : a.Good) (hb : b.Good) (hc : c.Good)
    (h : 0 ≤ t ∧ t ≤ 1) : (Packing.blend3 t a b c).Good :=
  (ha.blend hb h).blend (hb.blend hc h) h

theorem Arc.good {u : Arc} {w : Box ℝ} (h : u.ok = true) (hw : w.Unit) :
    (u.atBox w).Good := by
  cases u <;> simp only [Arc.ok,Bool.and_eq_true] at h
  · exact (Square.good h.1 hw).blend (Square.good h.2 hw) hw.2.1
  · exact (Square.good h.1.1 hw).blend3 (Square.good h.1.2 hw) (Square.good h.2 hw) hw.2.1
  · obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := h
    exact ((Square.good ha hw).blend3 (Square.good hb hw) (Square.good hc hw) hw.2.1).blend
      ((Square.good hb hw).blend3 (Square.good hc hw) (Square.good hd hw) hw.2.1) hw.2.1

theorem Panel.good {u : Panel} {w : Box ℝ} (h : u.ok = true) (hw : w.Unit) :
    (u.atBox w).Good := by
  simp only [Panel.ok,Bool.and_eq_true] at h
  exact (Arc.good h.1 hw).blend (Arc.good h.2 hw) hw.1

end
end SteinitzPrism.Packing
