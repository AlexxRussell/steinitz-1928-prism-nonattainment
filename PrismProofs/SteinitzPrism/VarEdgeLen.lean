module

public import PrismProofs.SteinitzPrism.VarAlg

@[expose] public section

/-! Toward the residual `VariationAlgebra`: the factor `L / sin θ` of `edgeTerm`,
`√|b-a|² / √(1-c²)`, equals `|det(N,a,b)| / (1-c)` on an edge of two unit-tangent planes. -/
namespace SteinitzPrism.Mesh
noncomputable section

theorem edge_length_ratio (N M a b : Vec3) (hN : dot3 N N = 1) (hM : dot3 M M = 1)
    (hNa : dot3 N a = 1) (hNb : dot3 N b = 1) (hMa : dot3 M a = 1) (hMb : dot3 M b = 1)
    (hnm : dot3 (cross3 N M) (cross3 N M) ≠ 0) :
    Real.sqrt (dot3 (b - a) (b - a)) / Real.sqrt (1 - dot3 N M ^ 2) =
      |det3 N a b| / (1 - dot3 N M) := by
  have hu1 : dot3 (b - a) N = 0 := by linear_combination (norm := vnorm) hNb - hNa
  have hu2 : dot3 (b - a) M = 0 := by linear_combination (norm := vnorm) hMb - hMa
  have P1 : dot3 (cross3 N M) (cross3 N M) • (b - a) =
      dot3 (b - a) (cross3 N M) • cross3 N M := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · linear_combination (norm := vnorm)
        (cross3 (cross3 N M) N).1 * hu2 - (cross3 (cross3 N M) M).1 * hu1
    · linear_combination (norm := vnorm)
        (cross3 (cross3 N M) N).2.1 * hu2 - (cross3 (cross3 N M) M).2.1 * hu1
    · linear_combination (norm := vnorm)
        (cross3 (cross3 N M) N).2.2 * hu2 - (cross3 (cross3 N M) M).2.2 * hu1
  have hb : b - a = (dot3 (b - a) (cross3 N M) / dot3 (cross3 N M) (cross3 N M)) • cross3 N M := by
    rw [div_eq_inv_mul, mul_smul, ← P1, smul_smul, inv_mul_cancel₀ hnm, one_smul]
  generalize dot3 (b - a) (cross3 N M) / dot3 (cross3 N M) (cross3 N M) = μ at hb
  have hL : dot3 (cross3 N M) (cross3 N M) = 1 - dot3 N M ^ 2 := by
    linear_combination (norm := vnorm) dot3 M M * hN + hM
  have hd : det3 N a b = μ * (1 - dot3 N M) := by
    rw [show det3 N a b = det3 N a (b - a) by vnorm, hb]
    linear_combination (norm := vnorm) μ * (dot3 N N * hMa + hN - dot3 N M * hNa)
  have hbb : dot3 (b - a) (b - a) = μ ^ 2 * (1 - dot3 N M ^ 2) := by
    rw [hb]
    linear_combination (norm := vnorm) μ ^ 2 * hL
  have hpos : 0 < 1 - dot3 N M ^ 2 := by
    rw [← hL]
    refine lt_of_le_of_ne ?_ (Ne.symm hnm)
    unfold dot3
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hc1 : 0 < 1 - dot3 N M := by nlinarith [hpos]
  have hs' : Real.sqrt (1 - dot3 N M ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hc' : 1 - dot3 N M ≠ 0 := hc1.ne'
  rw [hbb, hd, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hc1,
    mul_div_assoc, div_self hs', mul_one, mul_div_assoc, div_self hc', mul_one]

end
end SteinitzPrism.Mesh
