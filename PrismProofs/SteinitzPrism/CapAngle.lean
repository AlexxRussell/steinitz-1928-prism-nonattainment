module

public import PrismProofs.SteinitzPrism.PrismGeometry

@[expose] public section

/-! The first and the cap-centroid moments jointly give a tighter bound
on the angle between the caps. No use is made of either atlas. -/
namespace SteinitzPrism
open Finset
noncomputable section

theorem FaceVars.angle_obstruction (f : FaceVars) (hf : f.Feasible) (hb : 1/3 ≤ f.B) :
    0 < f.I1 + f.Ic := by
  have hgp := hf.gp_pos
  have hgm := hf.gm_pos
  have hwp := hf.wp_nonneg
  have hwm := hf.wm_nonneg
  have hke : f.dp = f.kp * f.gp := (div_mul_cancel₀ _ hgp.ne').symm
  have hme : f.dm = f.km * f.gm := (div_mul_cancel₀ _ hgm.ne').symm
  have hk : 0 ≤ f.kp := by unfold kp dp; positivity
  have hm : 0 ≤ f.km := by unfold km dm; positivity
  have hg : 0 ≤ f.g := div_nonneg hf.hq0 (by linarith only [hf.hp0])
  have hgq : f.g ≤ f.q := by
    change f.q / (1 + f.p) ≤ f.q
    rw [div_le_iff₀ (by linarith only [hf.hp0] : 0 < 1 + f.p)]
    linarith only [mul_nonneg hf.hq0 hf.hp0]
  have hk2 : f.kp ≤ 2 := by linarith only [hb,hf.hkp3,mul_nonneg hk hg]
  have hplus : -(f.p * (1 + f.p)) / 6 ≤ (f.a - f.gp) / 2 - f.p / 3 := by
    unfold a a_q gp
    linarith only [mul_nonneg hf.hq0 (sub_nonneg.mpr hgq)]
  have hminus : 0 ≤ (f.a - f.gm) / 2 + f.p / 3 := by
    have hqr : 0 ≤ 1 - f.p - f.q * f.r := by
      linarith only [mul_le_mul_of_nonneg_left hf.hr1.le hf.hq0,hf.hpq_lt]
    have hq : f.q = (1-f.p)*f.r := rfl
    have hid : (f.a - f.gm) / 2 + f.p / 3 = f.p * (1 - f.p - f.q * f.r) / 6 := by
      unfold a a_q gm
      rw [hq]
      ring
    rw [hid]
    exact div_nonneg (mul_nonneg hf.hp0 hqr) (by norm_num)
  have hp2 : f.p^2 < 1 := by nlinarith only [hf.hp0,hf.hp1]
  have ha : 0 ≤ f.a := by unfold a a_q; linarith only [hp2,sq_nonneg f.q]
  have hs : (f.p+f.q)^2 < 1 := by nlinarith only [hf.hp0,hf.hq0,hf.hpq_lt]
  have he : f.I1 + f.Ic = 1 - f.a + 3 * f.B * f.a / 2 +
      ((f.a - f.gp)/2 - f.p/3)*f.kp + ((f.a - f.gm)/2 + f.p/3)*f.km := by
    unfold I1 Ic X k m
    rw [hke,hme]
    ring
  rw [he]
  have hsafe : 0 < 1 - f.a/2 - f.p*(1+f.p)/3 := by
    unfold a a_q
    linarith only [hs,hf.hp1,mul_nonneg hf.hp0 hf.hq0]
  have hpp : 0 ≤ f.p * (1+f.p) := mul_nonneg hf.hp0 (by linarith only [hf.hp0])
  linarith only [hsafe,mul_le_mul_of_nonneg_right hb ha,
    mul_le_mul_of_nonneg_right hplus hk,mul_nonneg hminus hm,
    mul_le_mul_of_nonneg_left hk2 hpp]

theorem StationaryUnitPrism.angle_bound {n : ℕ} (P : StationaryUnitPrism n)
    (hv : P.V ≤ 4 * Real.sqrt 3) : P.B < 1 / 3 := by
  by_contra! hb
  have hn := P.hn6
  have hsum : 0 < ∑ i, P.F i * ((P.normFace i).I1 + (P.normFace i).Ic) := by
    apply sum_pos
    · exact fun i _ => mul_pos (P.hF_pos i) (FaceVars.angle_obstruction _ (P.side_feasible hv i).1 hb)
    · exact ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨_,h1,_,_,hc,_⟩ := P.global_moments
  simp only [mul_add,sum_add_distrib,h1,hc,add_zero,lt_self_iff_false] at hsum

end
end SteinitzPrism
