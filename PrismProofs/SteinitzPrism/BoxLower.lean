module

public import PrismProofs.SteinitzPrism.BoxCap
public import PrismProofs.SteinitzPrism.BoxShift
public import PrismProofs.SteinitzPrism.BoxCertified

@[expose] public section

namespace SteinitzPrism.FaceVars
noncomputable section
open Packing
variable {f : FaceVars} (hf : f.Feasible)
include hf

theorem Feasible.box_core (L r : ℝ) {c : Control ℝ} (hc : c.Good) :
    f.ev (f.box.core L r c) ≤ f.weight*(f.total L - f.baseDebit r) := by
  have hu : 0 < f.shiftUnit := by
    rw [shiftUnit,hf.box_G]
    exact mul_pos (sq_pos_of_pos hf.chartD_pos) hf.chartG_pos
  have hr : 0 ≤ f.residual c := hc.homogeneous _ hu
  have ⟨h1,h2,_⟩ := hf.box_pos
  rw [core_identity,hf.box_h,reexpand,← hf.box_eval_K]
  refine (sub_le_self _ (by positivity)).trans_eq ?_
  unfold weight mount
  rw [Box.E,sqr]
  ring

theorem Feasible.box_main (r : ℝ) {c : Control ℝ} (hc : c.Good) :
    f.ev (f.box.mainQ r c) ≤ f.mount * (f.box.S*f.saving r+4*c.nu/9) := by
  have hp := hc.2.1 f.Qss f.T0 f.Qtt hf.hQss hf.hQtt (by linarith only [hf.hPR])
  have hm : 0 < f.mount := mul_pos hf.box_pos.2.2 hf.factor_pos
  simp only [Box.mainQ,ev_add,ev_sub,ev_scale,hf.box_other,hf.box_constraint,hf.t11,hf.t22,
    hf.off,hf.box_h]
  norm_num [frac_real]
  have he : f.factor*f.box.E = f.mount := mul_comm _ _
  linear_combination mul_nonneg hm.le hp + 4*c.nu/9 * he

theorem Feasible.box_root (c : Control ℝ) :
    f.box.root c*f.chartL/Real.sqrt 3 = f.weight*((1+c.nu)*(f.H/Real.sqrt 3)) := by
  have hd := hf.chartD_pos
  have hw := hf.chartW_pos
  rw [Box.root,box_D,hf.box_G,hf.chart_det,weight,mount,factor,chartScale]
  norm_num [whole_real,sqr]
  field_simp

theorem Feasible.box_height : (4:ℝ)/9 ≤ f.H/Real.sqrt 3 := by
  have hs : 0 < Real.sqrt 3 := by positivity
  rw [le_div_iff₀ hs]
  have hsq : f.H^2 = f.u*f.w-f.v^2 :=
    Real.sq_sqrt (by linarith only [hf.hdet16])
  have hv : 0 ≤ f.H := Real.sqrt_nonneg _
  exact (sq_le_sq₀ (by positivity) hv).mp (by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),hsq]
    linarith only [hf.hdet16])

theorem Feasible.box_lower (L r : ℝ) {c : Control ℝ} (hc : c.Good) :
    (f.box.result L r c).atPoint f.chartS f.chartL ≤
      f.weight*(f.total L-f.debit r-f.H/Real.sqrt 3) := by
  change f.ev (f.box.core L r c+(f.box.mainQ r c).byR (sqr f.box.D)) -
    f.box.root c*f.chartL/Real.sqrt 3 ≤ _
  rw [ev_add,ev_scale,hf.box_root,box_D,sqr,← debit_split]
  have hh := mul_nonneg hf.weight_pos.le (mul_nonneg hc.1 (sub_nonneg.mpr hf.box_height))
  have hm := mul_le_mul_of_nonneg_right (hf.box_main r hc) (sq_nonneg f.chartD)
  have hk := hf.box_core L r hc
  unfold weight at hh hk ⊢
  linarith only [hh,hm,hk]

theorem Feasible.local_result {L r : ℝ} (h : f.box.Positive L r) :
    f.H/Real.sqrt 3 + f.debit r < f.total L := by
  obtain ⟨c,hc,h⟩ := h
  have he := lt_of_lt_of_le (h f.chartS f.chartL) (hf.box_lower L r hc)
  have hpos := pos_of_mul_pos_right he hf.weight_pos.le
  linarith only [hpos]

theorem Feasible.box_domain (hb : f.B < 1/3) : f.box.Domain := by
  have ⟨hl,hu⟩ := hf.chart_bounds hb
  exact ⟨hf.hp0,hf.hp1,hf.hr0,hf.hr1,hl,hu,hf.hB0,hb⟩

end
end SteinitzPrism.FaceVars
