module

public import PrismProofs.SteinitzPrism.BoxNorm

@[expose] public section

namespace SteinitzPrism.FaceVars
noncomputable section
variable {f : FaceVars} (hf : f.Feasible)
include hf

theorem Feasible.chart_B : 1-f.B = f.dp*f.dm*f.chartW := by
  have hp := hf.gp_pos
  have hm := hf.gm_pos
  have hb : 1-f.B = (f.dp+f.dm)/2 -
      f.dp*f.dm*(1+f.chartW*(f.chartZ^2-1+f.chartT^2*f.chartL^2))/2 := by
    rw [hf.hB_eq,hf.chart_c]
    unfold X kp km
    field_simp
    ring
  rw [hb]
  linear_combination (-f.dm*hf.chart_dp - f.dp*hf.chart_dm +
    f.dp*f.dm*hf.chart_recip)/2

theorem Feasible.chart_ends :
    f.dp = (1-f.B)*(1-f.chartX-f.chartZ) ∧
    f.dm = (1-f.B)*(1-f.chartX+f.chartZ) := by
  rw [hf.chart_B]
  constructor
  · linear_combination -f.dp*hf.chart_dm
  · linear_combination -f.dm*hf.chart_dp

theorem Feasible.chart_moments :
    f.X = f.B+(1-f.B)*f.chartX ∧ f.Z = (1-f.B)*f.chartZ := by
  obtain ⟨hp,hm⟩ := hf.chart_ends
  unfold X Z
  rw [hp,hm]
  constructor <;> ring

theorem Feasible.chart_inverse :
    f.chartW*((1-f.B)*((1-f.chartX)^2-f.chartZ^2)) = 1 := by
  have h := hf.chart_dp
  rw [hf.chart_ends.1] at h
  linarith only [h]

theorem Feasible.chart_angle :
    f.chartX^2+f.chartT^2*f.chartL^2 = f.B*((1-f.chartX)^2-f.chartZ^2) := by
  apply mul_left_cancel₀ hf.chartW_pos.ne'
  linear_combination hf.chart_inverse - hf.chart_recip

theorem Feasible.chart_bounds (h : f.B < 1/3) :
    -11/8 ≤ f.chartX ∧ f.chartX < 3/8 := by
  have ht : 0 ≤ f.chartT^2*f.chartL^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hz : 0 ≤ f.B*f.chartZ^2 := mul_nonneg hf.hB0 (sq_nonneg _)
  have hx : 2*f.chartX^2 + 2*f.chartX ≤ 1 := by
    linarith only [hf.chart_angle,ht,hz,mul_le_mul_of_nonneg_right h.le (sq_nonneg (1-f.chartX))]
  constructor
  · by_contra! hh
    nlinarith only [hx,hh,sq_nonneg (f.chartX+11/8)]
  · by_contra! hh
    nlinarith only [hx,hh,sq_nonneg (f.chartX-3/8)]

end
end SteinitzPrism.FaceVars
