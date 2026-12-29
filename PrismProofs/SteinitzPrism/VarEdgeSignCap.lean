module

public import PrismProofs.SteinitzPrism.VarEdgeSign

@[expose] public section

/-! Toward the residual: signs of the oriented heights on the cap edges used by
`variation`: positive on the top cap, negative on the bottom cap. -/
namespace SteinitzPrism.Mesh
noncomputable section

variable {n : ℕ}

theorem prev_ne_self (hn : 2 ≤ n) (i : Fin n) : prev i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [prev, Fin.val_mk] at h'
  have hi := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h0 | h0
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega)] at h'
    omega
  · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i.val - 1 < n by omega)] at h'
    omega

theorem prev_ne_succ (hn : 3 ≤ n) (i : Fin n) : prev i ≠ succ i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [prev, succ, Fin.val_mk] at h'
  have hi := i.isLt
  have e1 : (i.val + n - 1) % n = if i.val = 0 then n - 1 else i.val - 1 := by
    split_ifs with h0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
    · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show i.val - 1 < n by omega)]
  have e2 : (i.val + 1) % n = if i.val + 1 = n then 0 else i.val + 1 := by
    split_ifs with h1
    · rw [h1, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (show i.val + 1 < n by omega)]
  rw [e1, e2] at h'
  split_ifs at h' <;> omega

theorem not_incident_prev (hn : 3 ≤ n) (s : Bool) (i : Fin n) :
    ¬ incident s i (side (prev i)) := by
  intro h
  rcases h with h | h | h
  · simp at h
  · exact prev_ne_self (by omega) i (Sum.inr_injective h)
  · exact prev_ne_succ hn i (Sum.inr_injective h)

/-- The oriented height of a top cap edge is positive. -/
theorem top_det_pos (P : Planes n) (hT : Tangent P) (hP : OpenPrism P) (i : Fin n) :
    0 < det3 (P.normal (cap true)) (vertex P true (prev i)) (vertex P true i) := by
  obtain ⟨hTp, hSp, hSsp⟩ := vertex_dots P hT hP true (prev i)
  rw [succ_prev] at hSsp
  obtain ⟨hTi, hSi, hSsi⟩ := vertex_dots P hT hP true i
  have hnm := cross_ne_13 (det_ne_of_open hP true (prev i))
  rw [succ_prev] at hnm
  obtain ⟨μ, hb, hd, hc1⟩ := edge_param _ _ _ _ (hP.unit (cap true)) (hP.unit (side i))
    hTp hTi hSsp hSi hnm
  have hlt := hP.strict true i (side (prev i)) (not_incident_prev hP.hn true i)
  have hl1 : P.level (side (prev i)) = 1 := hT _
  rw [hl1] at hlt
  have hor := hP.orient true (prev i)
  rw [ite_eq_left rfl, one_mul, succ_prev] at hor
  have hdot : dot3 (P.normal (side (prev i))) (vertex P true i - vertex P true (prev i)) =
      μ * -det3 (P.normal (cap true)) (P.normal (side (prev i))) (P.normal (side i)) := by
    rw [hb]; vnorm
  have hsplit : dot3 (P.normal (side (prev i))) (vertex P true i - vertex P true (prev i)) =
      dot3 (P.normal (side (prev i))) (vertex P true i) -
        dot3 (P.normal (side (prev i))) (vertex P true (prev i)) := by vnorm
  have hμ : 0 < μ := by nlinarith
  rw [hd]
  exact mul_pos hμ hc1

/-- The oriented height of a bottom cap edge is negative. -/
theorem bottom_det_neg (P : Planes n) (hT : Tangent P) (hP : OpenPrism P) (i : Fin n) :
    det3 (P.normal (cap false)) (vertex P false (prev i)) (vertex P false i) < 0 := by
  obtain ⟨hBp, hSp, hSsp⟩ := vertex_dots P hT hP false (prev i)
  rw [succ_prev] at hSsp
  obtain ⟨hBi, hSi, hSsi⟩ := vertex_dots P hT hP false i
  have hnm := cross_ne_13 (det_ne_of_open hP false (prev i))
  rw [succ_prev] at hnm
  obtain ⟨μ, hb, hd, hc1⟩ := edge_param _ _ _ _ (hP.unit (cap false)) (hP.unit (side i))
    hBp hBi hSsp hSi hnm
  have hlt := hP.strict false i (side (prev i)) (not_incident_prev hP.hn false i)
  have hl1 : P.level (side (prev i)) = 1 := hT _
  rw [hl1] at hlt
  have hor := hP.orient false (prev i)
  rw [ite_eq_right Bool.false_ne_true, neg_one_mul, succ_prev] at hor
  have hdot : dot3 (P.normal (side (prev i))) (vertex P false i - vertex P false (prev i)) =
      μ * -det3 (P.normal (cap false)) (P.normal (side (prev i))) (P.normal (side i)) := by
    rw [hb]; vnorm
  have hsplit : dot3 (P.normal (side (prev i))) (vertex P false i - vertex P false (prev i)) =
      dot3 (P.normal (side (prev i))) (vertex P false i) -
        dot3 (P.normal (side (prev i))) (vertex P false (prev i)) := by vnorm
  have hμ : μ < 0 := by nlinarith
  rw [hd]
  exact mul_neg_of_neg_of_pos hμ hc1

end
end SteinitzPrism.Mesh
