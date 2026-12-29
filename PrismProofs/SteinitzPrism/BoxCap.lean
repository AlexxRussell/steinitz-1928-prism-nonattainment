module

public import PrismProofs.SteinitzPrism.BoxCost

@[expose] public section

namespace SteinitzPrism.FaceVars
noncomputable section
open Packing
variable {f : FaceVars} (hf : f.Feasible)
include hf

theorem Feasible.box_X : f.box.X = f.X := by
  rw [Box.X,box_H,box_B,box_x,hf.chart_moments.1]

theorem Feasible.box_I1 : f.box.I1 = f.I1 := by
  rw [Box.I1,hf.box_X,box_B,box_a]
  norm_num [I1,frac_real]
  ring

theorem Feasible.box_I2 : f.box.I2 = f.I2 := by
  rw [Box.I2,hf.box_X,box_B,box_a,box_M]
  norm_num [I2,frac_real,sqr]
  ring

theorem Feasible.third_eq : f.third = (1-f.B)*f.chartZ^2+(1-f.B)*f.a/2-f.A := by
  have hh : 0 < 1-f.B := by linarith only [hf.hB_le]
  rw [third,hf.chart_moments.2]
  field_simp

theorem Feasible.box_Ic : f.box.G*(f.Ic+f.a*(1-f.B)) = (1-f.B)*
    ((f.box.Aplus+f.box.Aminus)*(1-f.chartX)+(f.box.Aplus-f.box.Aminus)*f.chartZ)/2 := by
  have hp : f.box.G*(ap f.p f.q*f.km) = f.box.Aplus*f.dm := by
    rw [Box.G,box_Gm,Box.Aplus,sqr,box_ap,km]
    have hm := hf.gm_pos
    field_simp
  have hm : f.box.G*(am f.p f.q*f.kp) = f.box.Aminus*f.dp := by
    rw [hf.box_G,chartG,hf.chart_end.2,kp,Box.Aminus,box_Gm,box_p]
    have hp := hf.gp_pos
    norm_num [sqr,whole_real]
    field_simp
    ring
  have h : f.Ic+f.a*(1-f.B) = (ap f.p f.q*f.km+am f.p f.q*f.kp)/2 := by
    unfold Ic a k m ap am
    ring
  rw [h,← mul_div_assoc,mul_add,hp,hm,hf.chart_ends.1,hf.chart_ends.2]
  ring

theorem Feasible.box_K (L r : ℝ) :
    f.total L - f.baseDebit r = f.box.K L r -
        57/100*(1-f.B)*f.chartZ^2 + f.box.k4*(f.Ic+f.a*(1-f.B)) := by
  rw [Box.K,box_H,box_B,box_M,box_a,hf.box_I1,hf.box_I2,total,hf.third_eq]
  norm_num [baseDebit,Box.k4,box_B,frac_real,whole_real]
  ring

theorem Feasible.box_eval_K (L r : ℝ) :
    f.box.G*f.chartD^2*(f.total L - f.baseDebit r) =
      f.box.G*(f.chartD^2*f.box.K L r - 57/100*(1-f.B)*(f.box.R-f.r*f.chartS)^2) +
      f.box.k4*(1-f.B)*f.chartD*((f.box.Aplus+f.box.Aminus)*(1-f.chartX)*f.chartD+
      (f.box.Aplus-f.box.Aminus)*(f.box.R-f.r*f.chartS))/2 := by
  rw [hf.box_K,hf.box_coords.2.2.2]
  linear_combination f.chartD^2*f.box.k4*hf.box_Ic

end
end SteinitzPrism.FaceVars
