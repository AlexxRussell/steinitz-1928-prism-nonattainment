module

public import PrismProofs.SteinitzPrism.PrismGeometry

@[expose] public section

/-! Assemble the cyclic variations and the four moments. Only the local
inequalities remain as inputs at this stage. -/
namespace SteinitzPrism
noncomputable section
open Finset

def SixLocal : Prop := ∀ f : FaceVars, f.Feasible →
  ∃ θ : ℝ, f.H / Real.sqrt 3 + f.J_rho 1 θ < f.RHS_n6

def SevenLocal : Prop := ∀ f : FaceVars, f.Feasible →
  f.H / Real.sqrt 3 + f.J_rho (7 / 8) 0 < f.RHS_n7

theorem six_volume_bound : q20Volume ≤ 4 * Real.sqrt 3 := by
  have h := comparator_n6_arith
  have ht : q20Volume ^ 2 < 48 := by nlinarith only [h.2.2]
  have hs : (4 * Real.sqrt 3) ^ 2 = 48 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  nlinarith only [ht, hs, h.1, Real.sqrt_nonneg 3]

theorem stationary_six (hloc : SixLocal) (P : StationaryUnitPrism 6) :
    q20Volume < P.V := by
  by_contra! hv
  have hf := P.side_feasible (hv.trans six_volume_bound)
  have hp : ∀ i : Fin 6, ∃ θ : ℝ,
      (P.normFace i).H / Real.sqrt 3 + (P.normFace i).J_rho 1 θ < (P.normFace i).RHS_n6 :=
    fun i => hloc _ (hf i).1
  choose θ hθ using hp
  obtain ⟨hvol,h1,h2,h3,hc,hb⟩ := P.global_moments
  exact global_prism_contradiction_n6 (B := P.B) P.hVpos.le hv P.F
    (fun i => (P.normFace i).H) (fun i => (P.normFace i).A)
    (fun i => (P.normFace i).J_rho 1 (θ i))
    (fun i => (P.normFace i).I1) (fun i => (P.normFace i).I2)
    (fun i => (P.signedFace i).I3) (fun i => (P.normFace i).I3ub)
    (fun i => (P.normFace i).Ic) P.hF_pos (fun i => (hf i).2) hvol
    (P.cyclic_J_n6 θ) h1 h2 h3 hc hb hθ

theorem stationary_seven (hloc : SevenLocal) {n : ℕ} (hn : 7 ≤ n)
    (P : StationaryUnitPrism n) : 4 * Real.sqrt 3 < P.V := by
  by_contra! hv
  have hf := P.side_feasible hv
  obtain ⟨hvol,h1,h2,h3,hc,hb⟩ := P.global_moments
  exact global_prism_contradiction_n7 hn P.hVpos.le hv P.F
    (fun i => (P.normFace i).H) (fun i => (P.normFace i).A)
    (fun i => (P.normFace i).J_rho (7 / 8) 0)
    (fun i => (P.normFace i).I1) (fun i => (P.normFace i).I2)
    (fun i => (P.signedFace i).I3) (fun i => (P.normFace i).I3ub)
    (fun i => (P.normFace i).Ic) P.hF_pos (fun i => (hf i).2) hvol
    (P.cyclic_J_n7 hn (fun _ => 0)) h1 h2 h3 hc hb (fun i => hloc _ (hf i).1)
end
end SteinitzPrism
