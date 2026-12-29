module

public import PrismProofs.SteinitzPrism.BoxMetrics

@[expose] public section

namespace SteinitzPrism.FaceVars
noncomputable section
open Packing

def factor (f : FaceVars) := f.chartD^2/f.chartW
def ev (f : FaceVars) (q : Packing.Quad ℝ) := q.value f.chartS f.chartL
def mount (f : FaceVars) := f.box.E * f.factor
def weight (f : FaceVars) := f.mount*f.chartD^2

variable {f : FaceVars} (hf : f.Feasible)
include hf

theorem Feasible.factor_pos : 0 < f.factor :=
  div_pos (sq_pos_of_pos hf.chartD_pos) hf.chartW_pos
theorem Feasible.weight_pos : 0 < f.weight :=
  mul_pos (mul_pos hf.box_pos.2.2 hf.factor_pos) (sq_pos_of_pos hf.chartD_pos)

theorem Feasible.box_d : f.ev f.box.d =
    f.chartD^2*((1-f.chartX)^2-f.chartZ^2) := by
  have he : (f.box.R-f.r*f.chartS)^2 = (f.chartZ*f.chartD)^2 :=
    congrArg (·^2) hf.box_coords.2.2.2
  norm_num [ev,Box.d,Box.d0,Quad.value,box_D,sqr,whole_real,
    show f.box.x = f.chartX by rfl,show f.box.y = f.r by rfl]
  linarith only [he]

theorem Feasible.box_h : f.ev f.box.h = f.factor := by
  rw [Box.h,ev,Quad.scale,← ev,hf.box_d,box_H,factor]
  rw [eq_div_iff hf.chartW_pos.ne']
  linear_combination f.chartD^2*hf.chart_inverse

theorem Feasible.box_constraint : f.ev f.box.constraint = 0 := by
  rw [Box.constraint,ev,Quad.sub,Quad.scale,(show f.box.d.value f.chartS f.chartL = f.ev f.box.d from rfl),hf.box_d,Quad.value,box_D]
  have he : f.r^2 = (f.chartT*f.chartD)^2 := congrArg (·^2) hf.box_coords.2.2.1
  norm_num [sqr,whole_real,show f.box.x = f.chartX by rfl,
    show f.box.y = f.r by rfl,show f.box.B = f.B by rfl]
  linear_combination f.chartD^2 * hf.chart_angle + f.chartL^2 * he

theorem Feasible.box_norm (a b : ℝ) :
    f.ev (Quad.sq (b*f.box.G) (a*f.box.D-b*f.box.j)) =
    f.factor*(a^2*f.u+b^2*f.w+2*a*b*f.v) := by
  obtain ⟨hg,hj,_,_⟩ := hf.box_coords
  rw [ev,Quad.square,hg,hj,box_D,hf.chart_norm,factor,← mul_assoc (f.chartD^2/f.chartW) f.chartW,
    div_mul_cancel₀ _ hf.chartW_pos.ne']
  ring

theorem Feasible.box_uu : f.ev f.box.uu = f.factor*f.u := by
  simpa [Box.uu,whole_real] using hf.box_norm 1 0

theorem Feasible.box_ww : f.ev f.box.ww = f.factor*f.w := by
  simpa [Box.ww] using hf.box_norm 0 1

theorem Feasible.box_vv : f.ev f.box.vv = f.factor*f.v := by
  rw [ev,Box.vv,Quad.value,box_D,hf.box_coords.1,hf.box_coords.2.1,
    hf.chart_gram.2.1,factor,← mul_assoc (f.chartD^2/f.chartW) f.chartW,div_mul_cancel₀ _ hf.chartW_pos.ne']
  norm_num [whole_real]
  ring

theorem Feasible.box_pos_ev : f.ev f.box.pos = f.factor*f.Nsp := by
  rw [Box.pos,box_q]
  have h := hf.box_norm (1+f.q) (-f.p)
  rw [show (1+f.q)*f.box.D- -f.p*f.box.j = (1+f.q)*f.box.D+f.p*f.box.j by ring] at h
  rw [neg_mul] at h
  norm_num [whole_real,show f.box.p = f.p by rfl]
  rw [h,Nsp]
  ring

theorem Feasible.box_neg_ev : f.ev f.box.neg = f.factor*f.Nsm := by
  rw [Box.neg,box_q]
  have h := hf.box_norm (f.q-1) (-f.p)
  rw [show (f.q-1)*f.box.D- -f.p*f.box.j = (f.q-1)*f.box.D+f.p*f.box.j by ring] at h
  rw [neg_mul] at h
  norm_num [whole_real,show f.box.p = f.p by rfl]
  rw [h,Nsm]
  ring

end
end SteinitzPrism.FaceVars
