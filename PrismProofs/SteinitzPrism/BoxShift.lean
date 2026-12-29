module

public import PrismProofs.SteinitzPrism.BoxMatrix
public import PrismProofs.SteinitzPrism.BoxControl

@[expose] public section

namespace SteinitzPrism
noncomputable section
open Packing

theorem Packing.Control.Good.homogeneous {c : Control ℝ} (h : c.Good) (u : ℝ)
    {v : ℝ} (hv : 0 < v) :
    0 ≤ u^2 + 2*c.eta*u*v + c.eta2*v^2 := by
  have hp := mul_nonneg (h.2.2 (u/v)) (sq_nonneg v)
  have he : (u/v)^2*v^2 = u^2 := by rw [div_pow,div_mul_cancel₀ _ (sq_pos_of_pos hv).ne']
  have ht := div_mul_cancel₀ u hv.ne'
  have hh : 2*c.eta*(u/v)*v^2 = 2*c.eta*u*v := by
    linear_combination 2*c.eta*v*ht
  linarith only [hp,he,hh]

namespace FaceVars
variable (f : FaceVars)

def shiftUnit := f.chartD^2*f.box.G
def residual (c : Control ℝ) := (f.ev f.box.sh)^2 +
    2*c.eta*f.ev f.box.sh*f.shiftUnit + c.eta2*f.shiftUnit^2

theorem box_shift2 : f.ev f.box.sh2 = f.ev f.box.sh + f.box.k*f.r*f.chartS := by
  rw [Box.sh2,ev_add,box_y]
  congr 1
  norm_num [ev_mk,whole_real]

theorem box_shift : f.box.G*f.ev f.box.d = f.box.G*f.box.d0 +
    f.box.k*f.r*f.chartS - f.ev f.box.sh := by
  simp only [Box.d,Box.sh,ev_mk,box_y,sqr]
  norm_num [whole_real]
  ring

theorem penalty_identity (c : Control ℝ) :
    f.ev (f.box.penalty c) =
      (f.box.G*f.ev f.box.d)*f.ev f.box.sh2+f.residual c := by
  rw [box_shift,Box.penalty]
  simp only [ev_add,ev_scale,ev_mk,box_shift2,box_D,box_y,sqr]
  norm_num [whole_real,residual,shiftUnit]
  ring

theorem core_identity (L r : ℝ) (c : Control ℝ) :
    f.ev (f.box.core L r c) =
      f.ev f.box.h * (f.box.G*f.box.bp*f.box.bm) *
        (f.box.K0 L r - 57/100*(1-f.B)*f.ev f.box.sh2) -
      57/100*(1-f.B)^2*f.box.bp*f.box.bm*f.residual c := by
  rw [Box.core,ev_sub,ev_scale,ev_scale,penalty_identity,Box.h,ev_scale,box_H]
  norm_num [sqr,frac_real]
  ring

theorem reexpand (L r : ℝ) :
    f.box.K0 L r - 57/100*(1-f.B)*f.ev f.box.sh2 =
    f.box.G*(f.chartD^2*f.box.K L r-57/100*(1-f.B)*(f.box.R-f.r*f.chartS)^2) +
      f.box.k4*(1-f.B)*f.chartD*((f.box.Aplus+f.box.Aminus)*(1-f.chartX)*f.chartD+
      (f.box.Aplus-f.box.Aminus)*(f.box.R-f.r*f.chartS))/2 := by
  rw [Box.K0,box_shift2,Box.sh,ev_mk,Box.k]
  norm_num [box_H,box_D,box_x,box_y,frac_real,whole_real,sqr]
  ring

end FaceVars
end
end SteinitzPrism
