module

public import PrismProofs.SteinitzPrism.VarStable
public import PrismProofs.SteinitzPrism.VarFamily

@[expose] public section

/-! Refinement of the reduction in `VarStable.lean`: the derivative of
`t ↦ surface (curve P v t)` near `0` is the explicit moment rate (verified in
`VarFamily.lean`), so it suffices to differentiate the rate at `0`. -/
namespace SteinitzPrism.Mesh
noncomputable section
open Finset Filter Topology

variable {n : ℕ}

/-- The moment rate has derivative `3 * variation P v` at `0`. -/
def SecondVariationAt0 (P : Planes n) : Prop :=
  ∀ v : Face n → Vec3, (∀ j, dot3 (v j) (P.normal j) = 0) → (∀ s, v (cap s) = 0) →
    HasDerivAt (momentRate P v) (3 * variation P v) 0

theorem secondVariation_of_rate (P : Planes n) (hT : Tangent P) (hP : OpenPrism P)
    (h : SecondVariationAt0 P) : SecondVariation P :=
  fun v hv hcap => ⟨momentRate P v, curve_first_variation_near P v hT hP hv, h v hv hcap⟩

theorem minimum_tangent_centered_stable_of_rate
    (h2 : ∀ Q : Planes n, OpenPrism Q → Tangent Q → SecondVariationAt0 Q) :
    ∀ P : Planes n, Minimum P → Tangent P → Centered P ∧ Stable P :=
  minimum_tangent_centered_stable_of_secondVariation
    (fun Q hQ hT => secondVariation_of_rate Q hT hQ (h2 Q hQ hT))

end
end SteinitzPrism.Mesh
