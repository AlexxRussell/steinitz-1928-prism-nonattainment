module

public import PrismProofs.SteinitzPrism.BoxLift
public import PrismProofs.SteinitzPrism.BoxAngle
public import PrismProofs.SteinitzPrism.SharpLocal

@[expose] public section

namespace SteinitzPrism
noncomputable section
open Packing

namespace Packing.Quad
def value (q : Quad ℝ) (s l : ℝ) := q.c+q.b*s+q.a*s^2+q.l*l^2

theorem add (u v : Quad ℝ) (s l : ℝ) : (u+v).value s l = u.value s l+v.value s l := by
  change (u.c+v.c)+(u.b+v.b)*s+(u.a+v.a)*s^2+(u.l+v.l)*l^2 = _
  unfold value
  ring

theorem sub (u v : Quad ℝ) (s l : ℝ) : (u-v).value s l = u.value s l-v.value s l := by
  change (u.c-v.c)+(u.b-v.b)*s+(u.a-v.a)*s^2+(u.l-v.l)*l^2 = _
  unfold value
  ring

theorem scale (u : Quad ℝ) (a s l : ℝ) : (u.byR a).value s l = u.value s l*a := by
  unfold value byR
  ring

theorem square (u a s l : ℝ) :
    (sq u a).value s l = (u+a*s)^2+a^2*l^2 := by
  norm_num [value,sq,whole_real]
  ring
end Packing.Quad

namespace FaceVars

def box (f : FaceVars) : Box ℝ := ⟨f.p,f.r,f.chartX,f.B⟩
variable (f : FaceVars)
theorem box_q : f.box.q = f.q := by
  norm_num [box,Box.q,whole_real,q]
theorem box_a : f.box.a = f.a := by
  rw [Box.a,box_q]
  norm_num [frac_real,whole_real,sqr,a,a_q,box]
  ring
theorem box_M : f.box.M = f.A := by
  rw [Box.M,box_a]
  norm_num [frac_real,whole_real,A,a,A_q]
  ring
theorem box_D : f.box.D = f.chartD := by
  norm_num [Box.D,box,chartD,sqr,whole_real,frac_real]
  ring
theorem box_R : f.box.R = f.chartR := by
  norm_num [Box.R,box,chartR,sqr,whole_real,frac_real]
  ring
theorem box_Gm : f.box.Gm = f.gm := by
  norm_num [Box.Gm,box,gm,q,sqr,whole_real,frac_real]
  ring
theorem box_ap : f.box.ap = ap f.p f.q := by
  rw [Box.ap,box_a]
  norm_num [frac_real,ap,box,a]
  ring
theorem box_am : f.box.am = am f.p f.q := by
  rw [Box.am,box_a]
  norm_num [frac_real,am,box,a]
  ring
theorem box_bp : f.box.bp = bp f.p f.q := by
  rw [Box.bp,box_a,box_q]
  norm_num [whole_real,frac_real,a,a_q,bp]
  ring
theorem box_bm : f.box.bm = bm f.p f.q := by
  rw [Box.bm,box_a,box_q]
  norm_num [whole_real,frac_real,a,a_q,bm]
  ring
theorem box_H : f.box.H = 1-f.B := by norm_num [Box.H,box,whole_real]

variable {f : FaceVars} (hf : f.Feasible)
include hf
theorem Feasible.chart_end :
    ap f.p f.q = (1+f.p)*f.gp ∧ am f.p f.q = (1-f.p)*f.gm := by
  have hp : 0 < 1+f.p := by linarith only [hf.hp0]
  unfold ap am gp gm g a_q q
  constructor
  · field_simp; ring
  · ring

theorem Feasible.box_G : f.box.G = f.chartG := by
  rw [Box.G,box_ap,box_Gm,hf.chart_end.1,chartG]

theorem Feasible.box_pos : 0 < f.box.bp ∧ 0 < f.box.bm ∧ 0 < f.box.E := by
  have hp : 0 < bp f.p f.q := by
    unfold bp
    nlinarith only [hf.hq0,hf.hp0,hf.hpq_lt,sq_nonneg f.p]
  have hm : 0 < bm f.p f.q := by
    have h : 0 < 1-f.q := by linarith only [hf.hp0,hf.hpq_lt]
    unfold bm
    linarith only [mul_pos h (show 0 < 3+f.q from by linarith only [hf.hq0]),sq_nonneg f.p]
  have := hf.chartG_pos
  rw [Box.E,hf.box_G,box_bp,box_bm,sqr]
  exact ⟨hp,hm,by positivity⟩

theorem Feasible.box_coords :
    f.box.G = f.chartScale*f.chartD ∧ f.box.j = f.chartJ*f.chartD ∧
    f.r = f.chartT*f.chartD ∧ f.box.R-f.r*f.chartS = f.chartZ*f.chartD := by
  have hd := hf.chartD_pos
  rw [hf.box_G,box_R]
  refine ⟨(div_mul_cancel₀ _ hd.ne').symm,?_,(div_mul_cancel₀ _ hd.ne').symm,?_⟩
  · norm_num [Box.j,box,frac_real,chartJ,chartT]
    field_simp
  · unfold chartZ chartU chartT
    field_simp

end FaceVars
end
end SteinitzPrism
