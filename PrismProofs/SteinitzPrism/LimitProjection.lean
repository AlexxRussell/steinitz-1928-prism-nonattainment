module

public import PrismProofs.SteinitzPrism.LimitFlat

@[expose] public section

namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Finset SphereProof
variable {n : ℕ} {P : Planes n}

theorem product_bound {A B c d e f : ℝ}
    (hc : |c| ≤ A) (hd : |d| ≤ B) (he : |e| ≤ A) (hf : |f| ≤ B) :
    |c*d+e*f| ≤ 2*A*B := by
  have ha := (abs_nonneg _).trans hc
  have h1 := mul_le_mul hc hd (abs_nonneg _) ha
  have h2 := mul_le_mul he hf (abs_nonneg _) ha
  rw [← abs_mul] at h1 h2
  exact (abs_add_le _ _).trans (by linarith only [h1,h2])

theorem face_triangle (h : OpenPrism P) {j : Face n} {x y z : Vec3}
    (hx : On P j x) (hy : On P j y) (hz : On P j z) :
    |det3 (P.normal j) (x-z) (y-z)| ≤ 4*(deg j:ℝ)^2*area P j := by
  let r : Fin (deg j) := ⟨0,by cases j <;> simp [deg]; have := h.hn; omega⟩
  let a := 2*area P j
  have ha : 0 < a := by unfold a; have := area_pos h j; positivity
  let u := det3 (P.normal j) (x-z) (y-z)
  have bnd (i : Fin (deg j)) :
      |fan P j (point P j r) i * u| ≤ 2*((deg j:ℝ)*a)*a := by
    unfold u fan
    rw [d_relation]
    have hb := chord_step h hx hz i
    rw [d_swap,abs_neg] at hb
    exact product_bound (chord_bound h hx hz r i rfl) (chord_step h hy hz i)
      (chord_bound h hy hz r i rfl) hb
  have he : |a*u| ≤ ∑ _i : Fin (deg j), 2*((deg j:ℝ)*a)*a := by
    have hsum : (∑ i, fan P j (point P j r) i) = a := fan_sum _ _ _
    conv_lhs => arg 1; lhs; rw [← hsum]
    rw [sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => bnd i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,abs_mul,abs_of_pos ha] at he
  apply le_of_mul_le_mul_left _ ha
  change a*|u| ≤ _
  exact he.trans_eq (by unfold a; ring)

theorem dot_unit_le (v w : Vec3) (hv : dot3 v v = 1) (hw : dot3 w w = 1) :
    |dot3 v w| ≤ 1 := by
  rw [abs_le]
  unfold dot3 at *
  constructor
  · linarith only [hv,hw,sq_nonneg (v.1+w.1),sq_nonneg (v.2.1+w.2.1),sq_nonneg (v.2.2+w.2.2)]
  · linarith only [hv,hw,sq_nonneg (v.1-w.1),sq_nonneg (v.2.1-w.2.1),sq_nonneg (v.2.2-w.2.2)]

theorem projected_face (h : OpenPrism P) {j : Face n} {x y z : Vec3} {v : Vec3}
    (hx : On P j x) (hy : On P j y) (hz : On P j z) (hv : dot3 v v = 1) :
    |det3 v (x-z) (y-z)| ≤ 4*((n:ℝ)+4)^2*surface P := by
  have hxz : dot3 (P.normal j) (x-z) = 0 := by rw [dot_sub,hx.2,hz.2,sub_self]
  have hyz : dot3 (P.normal j) (y-z) = 0 := by rw [dot_sub,hy.2,hz.2,sub_self]
  have hd : (deg j:ℝ) ≤ n+4 := by
    exact_mod_cast (show deg j ≤ n+4 by cases j <;> simp [deg])
  rw [← normal_det (P.normal j) _ _ _ (h.unit j) hyz,hxz,zero_mul,sub_zero,abs_mul]
  have hab : 0 ≤ area P j := (area_pos h j).le
  have hle := mul_le_mul (dot_unit_le _ _ (h.unit j) hv) (face_triangle h hx hy hz)
    (abs_nonneg _) zero_le_one
  rw [one_mul] at hle
  exact hle.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hd 2) (by norm_num)) (area_le h j) hab (by positivity))

end
end SteinitzPrism.Mesh.Closure
