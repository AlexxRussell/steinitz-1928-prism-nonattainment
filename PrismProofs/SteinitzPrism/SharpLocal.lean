module

public import PrismProofs.SteinitzPrism.CapAngle

@[expose] public section

/-! A uniform scalar inequality. Retain the exact third moment and use
the full two by two local matrix before summing over the normal cycle. -/
namespace SteinitzPrism
noncomputable section
open Finset

def FaceVars.third (f : FaceVars) :=
  f.Z ^ 2 / (1 - f.B) + (1 - f.B) * f.a / 2 - f.A

def FaceVars.edgeRate (f : FaceVars) (r z : ℝ) :=
  ((1 + z)^2 / 3 + f.p^2 / 9) / 8 - r * ((1 + z)^2 - 25*f.q^2/22) / 12

def FaceVars.debit (f : FaceVars) (r : ℝ) :=
  (1 + f.p^2/3) * (f.Qtt/2 + f.edgeRate r f.q * f.Ap + f.edgeRate r (-f.q) * f.Am)

def FaceVars.total (f : FaceVars) (L : ℝ) :=
  L * f.A + (33/20 + 11*f.B/4) * f.I1 + (33/20 + 3*f.B) * f.I2 +
    (-57/100) * f.third + (1/5 + 2*f.B) * f.Ic

def SharpLocal (L r : ℝ) : Prop := ∀ f : FaceVars, f.Feasible → f.B < 1/3 →
  f.H / Real.sqrt 3 + f.debit r < f.total L

theorem SignedFaceVars.third_invariant (sf : SignedFaceVars) (h : |sf.p| + |sf.q| < 1) :
    sf.toFaceVars.third = sf.I3 := by
  have hv := sf.toFaceVars_invariance h 0 0
  have hz := (sf.toFaceVars_cap_eq h).2.1
  rw [FaceVars.third,hv.1,hv.2.1,hz, show sf.toFaceVars.B = sf.B by rfl]
  unfold SignedFaceVars.I3 SignedFaceVars.a SignedFaceVars.A A_q a_q
  ring

namespace FaceVars
variable {f : FaceVars}

theorem gram_nonneg (hf : f.Feasible) (i j : ℝ) :
    0 ≤ i^2*f.u + j^2*f.w - 2*i*j*f.v := by
  apply nonneg_of_mul_nonneg_right _ hf.hu_pos
  have hd : 0 ≤ f.u * f.w - f.v ^ 2 := by linarith only [hf.hdet16]
  nlinarith only [sq_nonneg (i*f.u-j*f.v),mul_nonneg (sq_nonneg j) hd]

theorem weights_pos (hf : f.Feasible) : 0 ≤ f.Ap ∧ 0 ≤ f.Am := by
  have hbp : 0 < bp f.p f.q := by
    unfold bp
    nlinarith only [hf.hq0,hf.hp0,hf.hpq_lt,sq_nonneg f.p]
  have hbm : 0 < bm f.p f.q := by
    have h : 0 < 1-f.q := by linarith only [hf.hp0,hf.hpq_lt]
    unfold bm
    linarith only [mul_pos h (show 0 < 3+f.q from by linarith only [hf.hq0]),sq_nonneg f.p]
  refine ⟨add_nonneg hbp.le (div_nonneg (by unfold Nsp; linarith only [gram_nonneg hf (1+f.q) f.p]) hbp.le),
    add_nonneg hbm.le (div_nonneg ?_ hbm.le)⟩
  unfold Nsm
  linarith only [gram_nonneg hf (1-f.q) (-f.p)]

theorem debit_eq (f : FaceVars) (r : ℝ) :
    f.debit r = f.J_rho (2*r-1) 0 +
      (1+f.p^2/3) * (1-r) * (2*f.p^2/3 + 25*f.q^2/11) * (f.Ap+f.Am) / 24 := by
  simp only [debit,edgeRate,J_rho,Cstar,muM_q,M0,D0,abs_zero]
  ring

theorem debit_bound (hf : f.Feasible) {r : ℝ} (hr : r ≤ 1) :
    f.J_rho (2*r-1) 0 ≤ f.debit r := by
  rw [debit_eq]
  obtain ⟨ha,hb⟩ := weights_pos hf
  have : 0 ≤ 1-r := sub_nonneg.mpr hr
  exact le_add_of_nonneg_right (by positivity)
end FaceVars

theorem sharp_global {n : ℕ} (P : StationaryUnitPrism n) {L r : ℝ}
    (hL : 0 ≤ L) (hr : r ≤ 1) (h : SharpLocal L r) (hv : P.V ≤ 4 * Real.sqrt 3)
    (hj : 0 ≤ ∑ i, P.F i * (P.normFace i).J_rho (2*r-1) 0) :
    (4 * (n:ℝ))^2 < 3 * (L * P.V)^2 := by
  have hn := P.hn6
  have hf := P.side_feasible hv
  obtain ⟨hvol,h1,h2,h3,hc,_⟩ := P.global_moments
  refine global_moment_contradiction_core (by omega : 0 < n)
    L (33/20 + 11*P.B/4) (33/20 + 3*P.B) (-57/100) (1/5 + 2*P.B) P.V
    (by norm_num) hL P.hVpos.le P.F (fun i => (P.normFace i).H) (fun i => (P.normFace i).A)
    (fun i => (P.normFace i).J_rho (2*r-1) 0) (fun i => (P.normFace i).I1)
    (fun i => (P.normFace i).I2) (fun i => (P.signedFace i).I3)
    (fun i => (P.normFace i).third) (fun i => (P.normFace i).Ic)
    P.hF_pos (fun i => (hf i).2) hvol hj h1 h2 h3 hc ?_ ?_
  · exact fun i => ((P.signedFace i).third_invariant (P.hpq i)).symm.le
  · exact fun i => lt_of_le_of_lt (add_le_add_right (FaceVars.debit_bound (hf i).1 hr) _)
      (h _ (hf i).1 (P.angle_bound hv))

end
end SteinitzPrism
