module

public import PrismProofs.SteinitzPrism.LimitParabola

@[expose] public section

namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Finset SphereProof
variable {n : ℕ} {P : Planes n}

def Small (x : Vec3) (K : ℝ) := |x.1| ≤ K ∧ |x.2.1| ≤ K ∧ |x.2.2| ≤ K

theorem small_of_unit {x : Vec3} (h : dot3 x x = 1) : Small x 1 := by
  have h1 := dot_unit_le x (1,0,0) h (by norm_num [dot3])
  have h2 := dot_unit_le x (0,1,0) h (by norm_num [dot3])
  have h3 := dot_unit_le x (0,0,1) h (by norm_num [dot3])
  simp [dot3] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

theorem cross_small (h : OpenPrism P) {a b z : Vec3}
    (ha : Inside P a) (hb : Inside P b) (hz : Inside P z) :
    Small (cross3 (a-z) (b-z)) (multiplier n*surface P) := by
  have h1 := triangle_estimate (v := (1,0,0)) h (by norm_num [dot3]) ha hb hz
  have h2 := triangle_estimate (v := (0,1,0)) h (by norm_num [dot3]) ha hb hz
  have h3 := triangle_estimate (v := (0,0,1)) h (by norm_num [dot3]) ha hb hz
  simp [det3,dot3] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

theorem Small.cross {x y : Vec3} {K L : ℝ} (hx : Small x K) (hy : Small y L) :
    Small (cross3 x y) (2*K*L) := by
  have aux {a b c d : ℝ} (ha : |a| ≤ K) (hb : |b| ≤ L) (hc : |c| ≤ K) (hd : |d| ≤ L) :
      |a*b-c*d| ≤ 2*K*L := by
    simpa [sub_eq_add_neg] using product_bound ha hb (show |-c| ≤ K by simpa using hc) hd
  exact ⟨aux hx.2.1 hy.2.2 hx.2.2 hy.2.1, aux hx.2.2 hy.1 hx.1 hy.2.2,
    aux hx.1 hy.2.1 hx.2.1 hy.1⟩

theorem three_prod {a b c d e f K L : ℝ} (ha : |a| ≤ K) (hc : |c| ≤ K) (he : |e| ≤ K)
    (hb : |b| ≤ L) (hd : |d| ≤ L) (hf : |f| ≤ L) :
    |a*b+c*d+e*f| ≤ 3*K*L := by
  have h1 := product_bound ha hb hc hd
  have h2 : |e*f| ≤ K*L := by
    rw [abs_mul]
    exact mul_le_mul he hf (abs_nonneg _) ((abs_nonneg _).trans ha)
  exact (abs_add_le _ _).trans (by linarith only [h1,h2])

theorem Small.dot {x y : Vec3} {K L : ℝ} (hx : Small x K) (hy : Small y L) :
    |dot3 x y| ≤ 3*K*L :=
  three_prod hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2

theorem wedge (e d a b : Vec3) :
    dot3 e d * det3 d a b = det3 e (cross3 d a) (cross3 d b) := by
  unfold det3 dot3 cross3
  ring

theorem three_expand (e d a b c : Vec3) :
    dot3 e d * det3 a b c = dot3 e a * det3 d b c +
      dot3 e b * det3 d c a + dot3 e c * det3 d a b := by
  unfold det3 dot3 cross3
  ring

theorem box_volume {e d a b c : Vec3} {K : ℝ} (he : dot3 e e = 1)
    (ha : |dot3 e a| ≤ |dot3 e d|) (hb : |dot3 e b| ≤ |dot3 e d|)
    (hc : |dot3 e c| ≤ |dot3 e d|) (ua : Small (cross3 d a) K)
    (ub : Small (cross3 d b) K) (uc : Small (cross3 d c) K) :
    |dot3 e d| * |det3 a b c| ≤ 18*K^2 := by
  have h (u v : Vec3) (hu : Small (cross3 d u) K) (hv : Small (cross3 d v) K) :
      |dot3 e d*det3 d u v| ≤ 6*K^2 := by
    rw [wedge]
    exact ((small_of_unit he).dot (hu.cross hv)).trans_eq (by ring)
  have hh := three_prod ha hb hc (h b c ub uc) (h c a uc ua) (h a b ua ub)
  have hl : dot3 e a*(dot3 e d*det3 d b c)+dot3 e b*(dot3 e d*det3 d c a)+
      dot3 e c*(dot3 e d*det3 d a b) = dot3 e d*(dot3 e d*det3 a b c) := by
    rw [three_expand e d a b c]
    ring
  rw [hl,abs_mul,abs_mul] at hh
  by_cases hd : dot3 e d = 0
  · rw [hd,abs_zero,zero_mul]
    positivity
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hd)
  exact hh.trans_eq (by ring)
end
end SteinitzPrism.Mesh.Closure
