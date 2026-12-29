module

public import PrismProofs.SteinitzPrism.BoxEnds

@[expose] public section

namespace SteinitzPrism.FaceVars
noncomputable section
open Packing

variable (f : FaceVars)
theorem ev_add (u v : Quad ℝ) : f.ev (u+v) = f.ev u + f.ev v := Quad.add u v _ _
theorem ev_sub (u v : Quad ℝ) : f.ev (u-v) = f.ev u - f.ev v := Quad.sub u v _ _
theorem ev_scale (u : Quad ℝ) (r : ℝ) : f.ev (u.byR r) = f.ev u*r := Quad.scale u r _ _
theorem ev_mk (c b a l : ℝ) : f.ev ⟨c,b,a,l⟩ =
    c+b*f.chartS+a*f.chartS^2+l*f.chartL^2 := rfl
theorem box_p : f.box.p = f.p := rfl
theorem box_y : f.box.y = f.r := rfl
theorem box_x : f.box.x = f.chartX := rfl
theorem box_B : f.box.B = f.B := rfl

variable {f} (hf : f.Feasible)
include hf

theorem Feasible.t11 : f.ev f.box.t11 = f.mount*f.Qss := by
  simp only [Box.t11,ev_add,ev_sub,ev_scale,hf.box_uu,hf.box_h,hf.box_n1,hf.box_n2,
    hf.box_n3,hf.box_n4,Box.f1,box_q,box_p,sqr]
  norm_num [whole_real,frac_real,Qss,Ms,mount]
  ring

theorem Feasible.t22 : f.ev f.box.t22 = f.mount*f.Qtt := by
  simp only [Box.t22,ev_add,ev_sub,ev_scale,hf.box_ww,hf.box_h,hf.box_n1,hf.box_n2,
    hf.box_n3,hf.box_n4,Box.f2,box_q,box_p,sqr]
  norm_num [whole_real,frac_real,Qtt,Mt,mount]
  ring

theorem Feasible.off : f.ev f.box.off = f.mount*(f.T0/3) := by
  simp only [Box.off,ev_add,ev_sub,ev_scale,hf.box_vv,hf.box_h,hf.box_n1,hf.box_n2,
    hf.box_n3,hf.box_n4,box_q,box_p]
  norm_num [whole_real,frac_real,T0,L0,mount]
  ring

end
end SteinitzPrism.FaceVars
