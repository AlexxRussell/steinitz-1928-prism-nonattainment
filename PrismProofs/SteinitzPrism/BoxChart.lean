module

public import PrismProofs.SteinitzPrism.FaceState
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The half difference of the stereographic cap vectors is the first
basis vector. All coordinates below use only the Gram matrix. -/
namespace SteinitzPrism.FaceVars
noncomputable section
variable (f : FaceVars)

def chartD := 1 + f.p + (1-f.p)*f.r^2/3
def chartG := (1+f.p)*f.gp*f.gm
def chartR := f.p*(1+f.p+(1-f.p)*f.r^2)/3
def chartT := f.r / f.chartD
def chartJ := 2*f.p*f.chartT/3
def chartScale := f.chartG / f.chartD
def chartU := f.chartR / f.chartD

def chartW := (f.w + 2*f.chartJ*f.v + f.chartJ^2*f.u)/f.chartScale^2
def chartS := (f.v+f.chartJ*f.u)/(f.chartScale*f.chartW)
def chartL := f.H/(f.chartScale*f.chartW)
def chartZ := f.chartU - f.chartT*f.chartS
def chartX := (1 - f.chartZ^2 - f.chartT^2*f.chartL^2 - 1/f.chartW)/2

variable {f} (hf : f.Feasible)
include hf

theorem Feasible.chartD_pos : 0 < f.chartD := by
  unfold chartD
  have : 0 < 1-f.p := sub_pos.mpr hf.hp1
  have := hf.hp0
  positivity

theorem Feasible.chartG_pos : 0 < f.chartG := by
  exact mul_pos (mul_pos (by linarith only [hf.hp0]) hf.gp_pos) hf.gm_pos

theorem Feasible.chartScale_pos : 0 < f.chartScale :=
  div_pos hf.chartG_pos hf.chartD_pos

theorem Feasible.chartW_pos : 0 < f.chartW := by
  refine div_pos ?_ (sq_pos_of_pos hf.chartScale_pos)
  apply pos_of_mul_pos_right _ hf.hu
  linarith only [sq_nonneg (f.v + f.chartJ*f.u), hf.hdet16]

theorem Feasible.chartL_pos : 0 < f.chartL :=
  div_pos (Real.sqrt_pos.mpr (by linarith only [hf.hdet16]))
    (mul_pos hf.chartScale_pos hf.chartW_pos)

theorem Feasible.chart_det : f.H = f.chartScale*f.chartW*f.chartL :=
  (mul_div_cancel₀ f.H (mul_pos hf.chartScale_pos hf.chartW_pos).ne').symm

theorem Feasible.chart_gram :
    f.u = f.chartW*(f.chartS^2 + f.chartL^2) ∧
    f.v = f.chartW*(f.chartScale*f.chartS - f.chartJ*(f.chartS^2 + f.chartL^2)) ∧
    f.w = f.chartW*((f.chartScale-f.chartJ*f.chartS)^2 + f.chartJ^2*f.chartL^2) := by
  have hg := hf.chartScale_pos
  have hw := hf.chartW_pos
  have h0 : f.chartW*f.chartScale^2 = f.w + 2*f.chartJ*f.v + f.chartJ^2*f.u :=
    div_mul_cancel₀ _ (sq_pos_of_pos hg).ne'
  have hs : f.chartS*(f.chartScale*f.chartW) = f.v+f.chartJ*f.u :=
    div_mul_cancel₀ _ (mul_pos hg hw).ne'
  have hH : f.H^2 = f.u*f.w - f.v^2 :=
    Real.sq_sqrt (by linarith only [hf.hdet16])
  have hu : f.u = f.chartW*(f.chartS^2 + f.chartL^2) := by
    apply mul_right_cancel₀ (mul_pos hw (sq_pos_of_pos hg)).ne'
    rw [hf.chart_det] at hH
    linear_combination f.u * h0 - hH - (f.chartS*(f.chartScale*f.chartW) +
      (f.v+f.chartJ*f.u)) * hs
  have hv : f.v = f.chartW*(f.chartScale*f.chartS - f.chartJ*(f.chartS^2 + f.chartL^2)) := by
    linear_combination -hs - f.chartJ * hu
  refine ⟨hu,hv,?_⟩
  linear_combination -h0 - 2*f.chartJ*hv - f.chartJ^2*hu

theorem Feasible.chart_factors :
    f.chartScale = f.gp*(f.chartU+1) ∧
    f.chartScale = f.gm*(1-f.chartU) ∧
    f.chartJ + f.g = f.gp*f.chartT ∧
    f.chartJ - f.r = -f.gm*f.chartT := by
  have hd := hf.chartD_pos
  have hp : 0 < 1 + f.p := by linarith only [hf.hp0]
  unfold chartScale chartG chartU chartR chartJ chartT
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    unfold chartD gm q
    ring
  · field_simp
    unfold chartD gp g q
    field_simp
    ring
  · field_simp
    unfold chartD gp g q
    field_simp
    ring
  · field_simp
    unfold chartD gm q
    ring

end
end SteinitzPrism.FaceVars
