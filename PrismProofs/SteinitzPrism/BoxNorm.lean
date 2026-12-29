module

public import PrismProofs.SteinitzPrism.BoxChart

@[expose] public section

namespace SteinitzPrism.FaceVars
noncomputable section
variable {f : FaceVars} (hf : f.Feasible)
include hf

theorem Feasible.chart_norm (a b : ℝ) :
    a^2*f.u + b^2*f.w + 2*a*b*f.v =
    f.chartW*(((a-b*f.chartJ)*f.chartS + b*f.chartScale)^2 +
      (a-b*f.chartJ)^2*f.chartL^2) := by
  obtain ⟨hu,hv,hw⟩ := hf.chart_gram
  rw [hu,hv,hw]
  ring

theorem Feasible.chart_inner (a b c d : ℝ) :
    a*c*f.u + b*d*f.w + (a*d+b*c)*f.v =
    f.chartW*(((a-b*f.chartJ)*f.chartS + b*f.chartScale) *
      ((c-d*f.chartJ)*f.chartS + d*f.chartScale) +
      (a-b*f.chartJ)*(c-d*f.chartJ)*f.chartL^2) := by
  obtain ⟨hu,hv,hw⟩ := hf.chart_gram
  rw [hu,hv,hw]
  ring

theorem Feasible.chart_wp :
    f.wp = f.gp^2*f.chartW*((f.chartZ+1)^2 + f.chartT^2*f.chartL^2) := by
  have ⟨hg,_,he,_⟩ := hf.chart_factors
  have hx : -f.g-1*f.chartJ = -(f.gp*f.chartT) := by linarith only [he]
  have h := hf.chart_norm (-f.g) 1
  rw [hx,hg] at h
  unfold wp chartZ
  linarith only [h]

theorem Feasible.chart_wm :
    f.wm = f.gm^2*f.chartW*((f.chartZ-1)^2 + f.chartT^2*f.chartL^2) := by
  have ⟨_,hg,_,he⟩ := hf.chart_factors
  have hx : -f.r-(-1)*f.chartJ = -f.gm*f.chartT := by linarith only [he]
  have h := hf.chart_norm (-f.r) (-1)
  rw [hx,hg] at h
  unfold wm chartZ
  linarith only [h]

theorem Feasible.chart_c :
    f.c = f.gp*f.gm*f.chartW*(f.chartZ^2 - 1 + f.chartT^2*f.chartL^2) := by
  obtain ⟨hg,hk,he,ht⟩ := hf.chart_factors
  have hp : -f.g-1*f.chartJ = -(f.gp*f.chartT) := by linarith only [he]
  have hm : -f.r-(-1)*f.chartJ = -f.gm*f.chartT := by linarith only [ht]
  have h := hf.chart_inner (-f.g) 1 (-f.r) (-1)
  rw [hp,hm,show (1:ℝ)*f.chartScale = f.gp*(f.chartU+1) by rw [one_mul,hg],
    show (-1:ℝ)*f.chartScale = -(f.gm*(1-f.chartU)) by rw [neg_one_mul,hk]] at h
  unfold c j chartZ
  linarith only [h]

theorem Feasible.chart_recip :
    f.chartW*(1-2*f.chartX-f.chartZ^2-f.chartT^2*f.chartL^2) = 1 := by
  unfold chartX
  have := hf.chartW_pos
  field_simp
  ring

theorem Feasible.chart_dp :
    f.dp*(f.chartW*(1-f.chartX+f.chartZ)) = 1 := by
  have hp := hf.gp_pos
  have hm : 0 < f.gp^2 + f.wp := add_pos_of_pos_of_nonneg (by positivity) hf.wp_nonneg
  unfold dp
  rw [div_mul_eq_mul_div, div_eq_iff hm.ne',hf.chart_wp]
  linear_combination f.gp^2 * hf.chart_recip

theorem Feasible.chart_dm :
    f.dm*(f.chartW*(1-f.chartX-f.chartZ)) = 1 := by
  have hp := hf.gm_pos
  have hm : 0 < f.gm^2 + f.wm := add_pos_of_pos_of_nonneg (by positivity) hf.wm_nonneg
  unfold dm
  rw [div_mul_eq_mul_div, div_eq_iff hm.ne',hf.chart_wm]
  linear_combination f.gm^2 * hf.chart_recip

end
end SteinitzPrism.FaceVars
