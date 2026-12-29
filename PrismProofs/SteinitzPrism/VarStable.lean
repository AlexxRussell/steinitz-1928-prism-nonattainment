module

public import PrismProofs.SteinitzPrism.VarFlux
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-! `Centered` is proved outright from `Minimum` and `Tangent`.
`Stable` is reduced, via a verified second-order necessary condition, to the
exact second-derivative identity `SecondVariation P` along the rational curve.
(The main file `Variation.lean` imports the sharper reductions.) -/
namespace SteinitzPrism.Mesh
noncomputable section
open Finset Filter Topology

variable {n : ℕ}

/-- Second-order necessary condition for a local minimum. -/
theorem second_order_test {f g : ℝ → ℝ} {c : ℝ} (hmin : IsLocalMin f 0)
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t) (hg0 : HasDerivAt g c 0) : 0 ≤ c := by
  by_contra hc0
  have hc : c < 0 := not_le.mp hc0
  have hg00 : g 0 = 0 := hmin.hasDerivAt_eq_zero hg.self_of_nhds
  have hslope := hasDerivAt_iff_tendsto_slope.mp hg0
  have hneg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope g 0 t < 0 := hslope.eventually (gt_mem_nhds hc)
  have hneg' : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope g 0 t < 0 :=
    hneg.filter_mono (nhdsWithin_mono (0 : ℝ)
      (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun ⦃_⦄ hx => ne_of_gt hx))
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t ∧ f 0 ≤ f t := hg.and hmin
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.mp hall
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hneg')
  set t := min ε δ / 2 with ht
  have ht0 : 0 < t := by rw [ht]; exact half_pos (lt_min hε hδ)
  have htε : t < ε := by
    have := min_le_left ε δ; rw [ht]; linarith
  have htδ : t < δ := by
    have := min_le_right ε δ; rw [ht]; linarith
  have hderiv : ∀ x ∈ Set.Icc 0 t, HasDerivAt f (g x) x := by
    intro x hx
    refine (hεP ?_).1
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hgneg : ∀ x ∈ Set.Ioo 0 t, g x < 0 := by
    intro x hx
    have hs := hδP (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx.1, hx.2])
      hx.1
    rw [slope_def_field, hg00, sub_zero, sub_zero] at hs
    by_contra hcon0
    have hcon := not_lt.mp hcon0
    have : 0 ≤ g x / x := div_nonneg hcon (le_of_lt hx.1)
    linarith
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f g ht0
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hft : f 0 ≤ f t := (hεP (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith)).2
  have hgξ := hgneg ξ hξ
  rw [hξeq, sub_zero] at hgξ
  have : f t - f 0 < 0 := by
    by_contra hcon0
    have hcon := not_lt.mp hcon0
    have : 0 ≤ (f t - f 0) / t := div_nonneg hcon (le_of_lt ht0)
    linarith
  linarith

/-- The exact second-derivative identity along the rational unit-normal curve
used to deduce `Stable` from minimality. -/
def SecondVariation (P : Planes n) : Prop :=
  ∀ v : Face n → Vec3, (∀ j, dot3 (v j) (P.normal j) = 0) → (∀ s, v (cap s) = 0) →
    ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => surface (curve P v t)) (g t) t) ∧
      HasDerivAt g (3 * variation P v) 0

theorem stable_of_min (P : Planes n) (hM : Minimum P) (hT : Tangent P)
    (h2 : SecondVariation P) : Stable P := by
  intro v hv hcap
  obtain ⟨g, hg, hg0⟩ := h2 v hv hcap
  have := second_order_test (curve_localMin P v hM hT hv) hg hg0
  linarith

/-- Verified: a tangent minimum is centered (first variation, no extra hypotheses). -/
theorem minimum_tangent_centered : ∀ P : Planes n, Minimum P → Tangent P → Centered P :=
  fun P hM hT => centered_of_min P hM hT

/-- Reduced form of the assigned theorem: the only extra input is the
calculus identity `SecondVariation`, stated as an independent obligation about
open tangent prisms (no minimality involved). -/
theorem minimum_tangent_centered_stable_of_secondVariation
    (h2 : ∀ Q : Planes n, OpenPrism Q → Tangent Q → SecondVariation Q) :
    ∀ P : Planes n, Minimum P → Tangent P → Centered P ∧ Stable P :=
  fun P hM hT => ⟨centered_of_min P hM hT, stable_of_min P hM hT (h2 P hM.1 hT)⟩

end
end SteinitzPrism.Mesh
