module

public import PrismProofs.SteinitzPrism.MeshConclusion

@[expose] public section

namespace SteinitzPrism.Mesh
noncomputable section
variable {n : ℕ} {P : Planes n}

theorem OpenPrism.surface_pos (h : OpenPrism P) : 0 < surface P := by
  have he := SphereProof.surface_pos h
  rw [SphereProof.support] at he
  exact he

theorem OpenPrism.volume_pos (h : OpenPrism P) : 0 < volume P := by
  rw [show volume P = SphereProof.T P P.level P.level P.level / 3
    from (SphereProof.vol P P.level).symm]
  exact div_pos (SphereProof.volume_pos h) (by norm_num)

theorem OpenPrism.quotient_pos (h : OpenPrism P) : 0 < quotient P := by
  have := h.surface_pos
  have := h.volume_pos
  unfold quotient
  positivity

def values (n : ℕ) : Set ℝ := {r | ∃ Q : Planes n, OpenPrism Q ∧ quotient Q = r}

theorem values_bdd (n : ℕ) : BddBelow (values n) := by
  refine ⟨0,?_⟩
  rintro v ⟨P,h,rfl⟩
  exact h.quotient_pos.le

theorem exists_prism (hn : 6 ≤ n) : ∃ Q : Planes n, OpenPrism Q := by
  rcases hn.eq_or_lt with he|hg
  · subst n
    obtain ⟨Q,h,_⟩ := six_competitor
    exact ⟨Q,h⟩
  · obtain ⟨Q,h,_⟩ := regular_competitor hg
    exact ⟨Q,h⟩

theorem values_nonempty (hn : 6 ≤ n) : (values n).Nonempty := by
  obtain ⟨Q,h⟩ := exists_prism hn
  exact ⟨_,Q,h,rfl⟩

theorem OpenPrism.inf_le (h : OpenPrism P) : sInf (values n) ≤ quotient P :=
  csInf_le (values_bdd n) ⟨_,h,rfl⟩

theorem infimum_strict (hi : ∀ P : Planes n, OpenPrism P →
    ∃ Q : Planes n, OpenPrism Q ∧ quotient Q < quotient P) (hp : OpenPrism P) :
    sInf (values n) < quotient P := by
  obtain ⟨Q,hq,h⟩ := hi P hp
  exact hq.inf_le.trans_lt h

end
end SteinitzPrism.Mesh
