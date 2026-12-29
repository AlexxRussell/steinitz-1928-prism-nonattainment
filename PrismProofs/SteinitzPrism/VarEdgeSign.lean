module

public import PrismProofs.SteinitzPrism.VarFlux
public import PrismProofs.SteinitzPrism.VarEdgeLen

@[expose] public section

/-! Toward the residual: on a vertical edge of an open tangent prism the oriented height
`det(S_i, Y_i, X_i)` is positive, so there `L / sin θ = det(S_i, Y_i, X_i) / (1 - c)`. -/
namespace SteinitzPrism.Mesh
noncomputable section

variable {n : ℕ}

theorem edge_param (N M a b : Vec3) (hN : dot3 N N = 1) (hM : dot3 M M = 1)
    (hNa : dot3 N a = 1) (hNb : dot3 N b = 1) (hMa : dot3 M a = 1) (hMb : dot3 M b = 1)
    (hnm : dot3 (cross3 N M) (cross3 N M) ≠ 0) :
    ∃ μ : ℝ, b - a = μ • cross3 N M ∧ det3 N a b = μ * (1 - dot3 N M) ∧ 0 < 1 - dot3 N M := by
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
  have hpos : 0 < 1 - dot3 N M ^ 2 := by
    rw [← hL]
    refine lt_of_le_of_ne ?_ (Ne.symm hnm)
    unfold dot3
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hc1 : 0 < 1 - dot3 N M := by nlinarith [hpos]
  exact ⟨μ, hb, hd, hc1⟩

/-- The oriented height of a vertical edge is positive. -/
theorem vertical_det_pos (P : Planes n) (hT : Tangent P) (hP : OpenPrism P) (i : Fin n) :
    0 < det3 (P.normal (side i)) (vertex P false i) (vertex P true i) := by
  obtain ⟨hTi, hSi, hSsi⟩ := vertex_dots P hT hP true i
  obtain ⟨hBi, hSi0, hSsi0⟩ := vertex_dots P hT hP false i
  obtain ⟨μ, hb, hd, hc1⟩ := edge_param _ _ _ _ (hP.unit (side i)) (hP.unit (side (succ i)))
    hSi0 hSi hSsi0 hSsi (cross_ne_of_det (det_ne_of_open hP true i))
  have hni : ¬ incident false i (cap true) := by simp [incident]
  have hlt := hP.strict false i (cap true) hni
  have hT1 : P.level (cap true) = 1 := hT _
  rw [hT1] at hlt
  have hor := hP.orient true i
  rw [ite_eq_left rfl, one_mul] at hor
  have hdot : dot3 (P.normal (cap true)) (vertex P true i - vertex P false i) =
      μ * det3 (P.normal (cap true)) (P.normal (side i)) (P.normal (side (succ i))) := by
    rw [hb]; vnorm
  have hsplit : dot3 (P.normal (cap true)) (vertex P true i - vertex P false i) =
      dot3 (P.normal (cap true)) (vertex P true i) -
        dot3 (P.normal (cap true)) (vertex P false i) := by vnorm
  have hμ : 0 < μ := by nlinarith
  rw [hd]
  exact mul_pos hμ hc1

/-- On a vertical edge, `L / sin θ = det(S_i, Y_i, X_i) / (1 - c)`. -/
theorem vertical_edge_factor (P : Planes n) (hT : Tangent P) (hP : OpenPrism P) (i : Fin n) :
    Real.sqrt (dot3 (vertex P true i - vertex P false i) (vertex P true i - vertex P false i)) /
        Real.sqrt (1 - dot3 (P.normal (side i)) (P.normal (side (succ i))) ^ 2) =
      det3 (P.normal (side i)) (vertex P false i) (vertex P true i) /
        (1 - dot3 (P.normal (side i)) (P.normal (side (succ i)))) := by
  obtain ⟨hTi, hSi, hSsi⟩ := vertex_dots P hT hP true i
  obtain ⟨hBi, hSi0, hSsi0⟩ := vertex_dots P hT hP false i
  rw [edge_length_ratio _ _ _ _ (hP.unit (side i)) (hP.unit (side (succ i))) hSi0 hSi hSsi0 hSsi
    (cross_ne_of_det (det_ne_of_open hP true i)), abs_of_pos (vertical_det_pos P hT hP i)]

end
end SteinitzPrism.Mesh
