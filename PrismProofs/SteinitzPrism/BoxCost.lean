module

public import PrismProofs.SteinitzPrism.BoxMatrix

@[expose] public section

namespace SteinitzPrism.FaceVars
noncomputable section
open Packing

variable (f : FaceVars)
def capP := (1-f.p/3)^2+f.q^2/3
def capM := (1+f.p/3)^2+f.q^2/3

def baseDebit (r : ℝ) :=
  f.box.S * (2*f.box.f2 - f.box.Ap - f.box.Am - f.box.bp*f.box.lp r - f.box.bm*f.box.lm r)

def saving (r : ℝ) :=
  f.Ntp/ap f.p f.q*f.capP/8 + f.Ntm/am f.p f.q*f.capM/8 +
    f.Nsp/bp f.p f.q*f.box.lp r + f.Nsm/bm f.p f.q*f.box.lm r - f.w/2

theorem box_S : f.box.S = 1+f.p^2/3 := by
  norm_num [Box.S,whole_real,frac_real,sqr,box_p]
  ring

theorem box_f2 : f.box.f2 = (1+f.q^2)/3 - f.p^2/9 := by
  norm_num [Box.f2,sqr,frac_real,whole_real,box_q,box_p]
  ring

theorem box_Ap : f.box.Ap = f.box.ap*f.capP/8 := by
  norm_num [Box.Ap,whole_real,frac_real,box_q,box_p,sqr,capP]
  ring
theorem box_Am : f.box.Am = f.box.am*f.capM/8 := by
  norm_num [Box.Am,whole_real,frac_real,box_q,box_p,sqr,capM]
  ring

theorem edge_sum : f.box.f2 =
    f.box.Ap+f.box.Am + bp f.p f.q*((1+f.q)^2/3+f.p^2/9)/8 +
      bm f.p f.q*((1-f.q)^2/3+f.p^2/9)/8 := by
  rw [box_Ap,box_Am,box_ap,box_am,box_f2]
  unfold capP capM ap am bp bm a_q
  ring

theorem rate_p (r : ℝ) :
    f.edgeRate r f.q = ((1+f.q)^2/3+f.p^2/9)/8 - f.box.lp r := by
  norm_num [Box.lp,edgeRate,whole_real,frac_real,sqr,box_q]
  ring
theorem rate_m (r : ℝ) :
    f.edgeRate r (-f.q) = ((1-f.q)^2/3+f.p^2/9)/8 - f.box.lm r := by
  norm_num [Box.lm,edgeRate,whole_real,frac_real,sqr,box_q]
  ring

theorem debit_split (r : ℝ) : f.baseDebit r - f.box.S*f.saving r = f.debit r := by
  have he : f.Qtt = f.w+2*f.box.f2 -
    (f.Nsp/bp f.p f.q*((1+f.q)^2/3+f.p^2/9)+
     f.Nsm/bm f.p f.q*((1-f.q)^2/3+f.p^2/9)+
     f.Ntp/ap f.p f.q*f.capP+f.Ntm/am f.p f.q*f.capM)/4 := by
    rw [box_f2]
    unfold Qtt Mt capP capM
    ring
  rw [baseDebit,saving,box_bp,box_bm,debit,← box_S,he,rate_p,rate_m,Ap,Am]
  linear_combination f.box.S*f.edge_sum

variable {f} (hf : f.Feasible)
include hf

theorem Feasible.box_other (r : ℝ) : f.ev (f.box.other r) = f.mount*f.saving r := by
  have ht : f.ev f.box.top*(f.box.E*f.box.Ap) = f.mount*(f.Ntp/ap f.p f.q)*f.capP/8 := by
    rw [← hf.box_n3,Box.n3,ev_scale,box_Ap]
    ring
  have hb : f.ev f.box.bot*(f.box.E*f.box.Am) = f.mount*(f.Ntm/am f.p f.q)*f.capM/8 := by
    rw [← hf.box_n4,Box.n4,ev_scale,box_Am]
    ring
  simp only [Box.other,ev_sub,ev_add,ev_scale,ht,hb,hf.box_n1,hf.box_n2,hf.box_ww,saving]
  norm_num [frac_real,mount]
  ring

end
end SteinitzPrism.FaceVars
