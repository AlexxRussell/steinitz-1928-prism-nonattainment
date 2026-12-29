module

public import PrismProofs.SteinitzPrism.BoxScale

@[expose] public section

namespace SteinitzPrism.FaceVars
noncomputable section
open Packing

variable {f : FaceVars} (hf : f.Feasible)
include hf

theorem Feasible.endpoints_pos : 0 < ap f.p f.q ∧ 0 < am f.p f.q := by
  rw [hf.chart_end.1,hf.chart_end.2]
  exact ⟨mul_pos (by linarith only [hf.hp0]) hf.gp_pos, mul_pos (sub_pos.mpr hf.hp1) hf.gm_pos⟩

theorem Feasible.box_top : f.ev f.box.top =
    f.chartD^2*((f.chartZ+1)^2+f.chartT^2*f.chartL^2) := by
  rw [ev,Box.top,Quad.square,box_D]
  have hz : f.box.R+f.chartD+ -f.box.y*f.chartS = (f.chartZ+1)*f.chartD := by
    rw [show f.box.y = f.r by rfl]
    linarith only [hf.box_coords.2.2.2]
  rw [hz,show f.box.y = f.r by rfl,hf.box_coords.2.2.1]
  ring

theorem Feasible.box_bot : f.ev f.box.bot =
    f.chartD^2*((f.chartZ-1)^2+f.chartT^2*f.chartL^2) := by
  rw [ev,Box.bot,Quad.square,box_D]
  have hz : f.box.R-f.chartD+ -f.box.y*f.chartS = (f.chartZ-1)*f.chartD := by
    rw [show f.box.y = f.r by rfl]
    linarith only [hf.box_coords.2.2.2]
  rw [hz,show f.box.y = f.r by rfl,hf.box_coords.2.2.1]
  ring

theorem Feasible.box_n1 : f.ev f.box.n1 = f.mount*(f.Nsp/bp f.p f.q) := by
  have hp : 0 < bp f.p f.q := (box_bp f) ▸ hf.box_pos.1
  rw [Box.n1,ev,Quad.scale,← ev,hf.box_pos_ev,mount,Box.E,box_bp]
  field_simp

theorem Feasible.box_n2 : f.ev f.box.n2 = f.mount*(f.Nsm/bm f.p f.q) := by
  have hp : 0 < bm f.p f.q := (box_bm f) ▸ hf.box_pos.2.1
  rw [Box.n2,ev,Quad.scale,← ev,hf.box_neg_ev,mount,Box.E,box_bm]
  field_simp

theorem Feasible.box_n3 : f.ev f.box.n3 = f.mount*(f.Ntp/ap f.p f.q) := by
  have hp : 0 < 1+f.p := by linarith only [hf.hp0]
  have htp : f.Ntp = (1+f.p)^2*f.wp := by
    unfold Ntp wp g
    rw [← q]
    field_simp
  rw [Box.n3,ev,Quad.scale,← ev,hf.box_top,box_ap,htp,hf.chart_wp,hf.chart_end.1,
    mount,factor]
  have hw := hf.chartW_pos
  have hg := hf.gp_pos
  field_simp

theorem Feasible.box_n4 : f.ev f.box.n4 = f.mount*(f.Ntm/am f.p f.q) := by
  have hp := sub_pos.mpr hf.hp1
  have htm : f.Ntm = (1-f.p)^2*f.wm := by
    unfold Ntm wm q
    ring
  rw [Box.n4,ev,Quad.scale,← ev,hf.box_bot,box_am,htm,hf.chart_wm,hf.chart_end.2,
    mount,factor]
  have hw := hf.chartW_pos
  have hg := hf.gm_pos
  field_simp

end
end SteinitzPrism.FaceVars
