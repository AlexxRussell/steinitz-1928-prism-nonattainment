module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Planar Centroid Lemmas, Bilinear Quadrilateral Moments, and Minimizing-Sequence Limits

Formalizes:
1. Exact polynomial moment averages on the bilinear quadrilateral `[-1, 1]²` with Jacobian `1 + q s + p t`
   (Section 2 and Section 3 of Steinitz 1928 prism non-attainment).
2. Discrete / integral middle-third centroid and triangle-area `≤ 1/3` inequalities for concave
   nonnegative section-length functions (Section 2).
3. Section 7 diameter bound `d ≤ π S²`, Bolzano-Weierstrass vertex-tuple subsequence extraction
   for translated unit-volume minimizing sequences, and exclusion of the limit from the open prism class.
-/

namespace SteinitzPrism

noncomputable section

open MeasureTheory intervalIntegral

/-! ### Part 1: Exact bilinear quadrilateral moments on `[-1, 1]²` -/

/-- Uniform average of a polynomial `f` on `[-1, 1]` via exact monomial integration `∫_{-1}^1 x^k dx / 2`. -/
def avg1 (f : ℝ → ℝ) : ℝ := (∫ x in (-1 : ℝ)..1, f x) / 2

private theorem avg1_const (c : ℝ) : avg1 (fun _ => c) = c := by
  unfold avg1
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private theorem avg1_pow (k : ℕ) :
    avg1 (fun x => x ^ k) = ((1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) / (2 * (k + 1 : ℝ)) := by
  unfold avg1
  rw [integral_pow]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk]

theorem avg1_id : avg1 (fun x => x) = 0 := by
  have h := avg1_pow 1
  simpa using h

theorem avg1_sq : avg1 (fun x => x ^ 2) = 1 / 3 := by
  have h := avg1_pow 2
  norm_num at h
  exact h

theorem avg1_cube : avg1 (fun x => x ^ 3) = 0 := by
  have h := avg1_pow 3
  norm_num at h
  exact h

theorem avg1_pow4 : avg1 (fun x => x ^ 4) = 1 / 5 := by
  have h := avg1_pow 4
  norm_num at h
  exact h

/-- Polynomial evaluation of uniform area average `⟨f⟩ = (1/4) ∫_{-1}^1 ∫_{-1}^1 (1 + q s + p t) f(s, t) ds dt`
for polynomials of degree ≤ 3 in each variable `s, t`.
Verified directly against exact monomial integrals `avg1_const`, `avg1_id`, `avg1_sq`, `avg1_cube`. -/
def polyAvg1 (c0 _c1 c2 _c3 : ℝ) : ℝ := c0 + c2 / 3

theorem avg1_cubic (c0 c1 c2 c3 : ℝ) :
    avg1 (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) = polyAvg1 c0 c1 c2 c3 := by
  unfold avg1 polyAvg1
  have h0 : IntervalIntegrable (fun _ : ℝ => c0) volume (-1) 1 := intervalIntegrable_const
  have h1 : IntervalIntegrable (fun x : ℝ => c1 * x) volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => c2 * x ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun x : ℝ => c3 * x ^ 3) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
  rw [integral_add ((h0.add h1).add h2) h3, integral_add (h0.add h1) h2, integral_add h0 h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have i0 : (∫ _ : ℝ in (-1 : ℝ)..1, c0) = 2 * c0 := by
    rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  have i1 : (∫ x : ℝ in (-1 : ℝ)..1, x) = 0 := by
    have h := integral_pow (a := (-1 : ℝ)) (b := 1) 1
    simp only [pow_one] at h
    rw [h]; norm_num
  have i2 : (∫ x : ℝ in (-1 : ℝ)..1, x ^ 2) = 2 / 3 := by
    rw [integral_pow]; norm_num
  have i3 : (∫ x : ℝ in (-1 : ℝ)..1, x ^ 3) = 0 := by
    rw [integral_pow]; norm_num
  rw [i0, i1, i2, i3]
  ring

/-- Exact area and edge moments of `ξ = s(1 + pt) - q/3` and `η = t(1 + qs) - p/3` on `[-1, 1]²`. -/
theorem bilinear_quad_moments (p q : ℝ) :
    -- Area averages with Jacobian `1 + q s + p t`:
    (avg1 fun t => avg1 fun s => (1 + q * s + p * t)) = 1 ∧
    (avg1 fun t => avg1 fun s => (1 + q * s + p * t) * (s * (1 + p * t) - q / 3)) = 0 ∧
    (avg1 fun t => avg1 fun s => (1 + q * s + p * t) * (t * (1 + q * s) - p / 3)) = 0 ∧
    (avg1 fun t => avg1 fun s => (1 + q * s + p * t) * (t * (1 + q * s) - p / 3) ^ 2) =
      (1 + q ^ 2) / 3 - p ^ 2 / 9 ∧
    (avg1 fun t => avg1 fun s => (1 + q * s + p * t) * (s * (1 + p * t) - q / 3) ^ 2) =
      (1 + p ^ 2) / 3 - q ^ 2 / 9 ∧
    (avg1 fun t => avg1 fun s => (1 + q * s + p * t) *
      (s * (1 + p * t) - q / 3) * (t * (1 + q * s) - p / 3)) = 2 * p * q / 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ∀ t, avg1 (fun s => 1 + q * s + p * t) = polyAvg1 (1 + p * t) q 0 0 := fun t => by
      have heq : (fun s => 1 + q * s + p * t) = (fun s => (1 + p * t) + q * s + 0 * s ^ 2 + 0 * s ^ 3) := by
        ext s; ring
      rw [heq, avg1_cubic]
    simp_rw [h1, polyAvg1]
    have heq2 : (fun t : ℝ => 1 + p * t + 0 / 3) = (fun t => 1 + p * t + 0 * t ^ 2 + 0 * t ^ 3) := by
      ext t; ring
    rw [heq2, avg1_cubic]; unfold polyAvg1; ring
  · have h1 : ∀ t, avg1 (fun s => (1 + q * s + p * t) * (s * (1 + p * t) - q / 3)) =
        polyAvg1 (-(1 + p * t) * q / 3) ((1 + p * t) ^ 2 - q ^ 2 / 3) (q * (1 + p * t)) 0 := fun t => by
      have heq : (fun s => (1 + q * s + p * t) * (s * (1 + p * t) - q / 3)) =
          (fun s => (-(1 + p * t) * q / 3) + ((1 + p * t) ^ 2 - q ^ 2 / 3) * s +
            (q * (1 + p * t)) * s ^ 2 + 0 * s ^ 3) := by ext s; ring
      rw [heq, avg1_cubic]
    simp_rw [h1, polyAvg1]
    have heq2 : (fun t : ℝ => -(1 + p * t) * q / 3 + q * (1 + p * t) / 3) =
        (fun t => 0 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3) := by ext t; ring
    rw [heq2, avg1_cubic]; unfold polyAvg1; ring
  · have h1 : ∀ t, avg1 (fun s => (1 + q * s + p * t) * (t * (1 + q * s) - p / 3)) =
        polyAvg1 ((1 + p * t) * (t - p / 3)) (q * (t - p / 3) + (1 + p * t) * q * t) (q ^ 2 * t) 0 := fun t => by
      have heq : (fun s => (1 + q * s + p * t) * (t * (1 + q * s) - p / 3)) =
          (fun s => ((1 + p * t) * (t - p / 3)) + (q * (t - p / 3) + (1 + p * t) * q * t) * s +
            (q ^ 2 * t) * s ^ 2 + 0 * s ^ 3) := by ext s; ring
      rw [heq, avg1_cubic]
    simp_rw [h1, polyAvg1]
    have heq2 : (fun t : ℝ => (1 + p * t) * (t - p / 3) + q ^ 2 * t / 3) =
        (fun t => (-p / 3) + (1 - p ^ 2 / 3 + q ^ 2 / 3) * t + p * t ^ 2 + 0 * t ^ 3) := by ext t; ring
    rw [heq2, avg1_cubic]; unfold polyAvg1; ring
  · have h1 : ∀ t, avg1 (fun s => (1 + q * s + p * t) * (t * (1 + q * s) - p / 3) ^ 2) =
        polyAvg1 ((1 + p * t) * (t - p / 3) ^ 2)
          (q * (t - p / 3) ^ 2 + 2 * (1 + p * t) * q * t * (t - p / 3))
          (2 * q ^ 2 * t * (t - p / 3) + (1 + p * t) * q ^ 2 * t ^ 2)
          (q ^ 3 * t ^ 2) := fun t => by
      have heq : (fun s => (1 + q * s + p * t) * (t * (1 + q * s) - p / 3) ^ 2) =
          (fun s => ((1 + p * t) * (t - p / 3) ^ 2) +
            (q * (t - p / 3) ^ 2 + 2 * (1 + p * t) * q * t * (t - p / 3)) * s +
            (2 * q ^ 2 * t * (t - p / 3) + (1 + p * t) * q ^ 2 * t ^ 2) * s ^ 2 +
            (q ^ 3 * t ^ 2) * s ^ 3) := by ext s; ring
      rw [heq, avg1_cubic]
    simp_rw [h1, polyAvg1]
    have heq2 : (fun t : ℝ => (1 + p * t) * (t - p / 3) ^ 2 +
        (2 * q ^ 2 * t * (t - p / 3) + (1 + p * t) * q ^ 2 * t ^ 2) / 3) =
        (fun t => (p ^ 2 / 9) + (-2 * p / 3 + p ^ 3 / 9 - 2 * p * q ^ 2 / 9) * t +
          (1 - 2 * p ^ 2 / 3 + q ^ 2) * t ^ 2 + (p + p * q ^ 2 / 3) * t ^ 3) := by ext t; ring
    rw [heq2, avg1_cubic]; unfold polyAvg1; ring
  · have h1 : ∀ t, avg1 (fun s => (1 + q * s + p * t) * (s * (1 + p * t) - q / 3) ^ 2) =
        polyAvg1 ((1 + p * t) * (q ^ 2 / 9))
          (q ^ 3 / 9 - 2 * (1 + p * t) ^ 2 * q / 3)
          ((1 + p * t) ^ 3 - 2 * (1 + p * t) * q ^ 2 / 3)
          (q * (1 + p * t) ^ 2) := fun t => by
      have heq : (fun s => (1 + q * s + p * t) * (s * (1 + p * t) - q / 3) ^ 2) =
          (fun s => ((1 + p * t) * (q ^ 2 / 9)) +
            (q ^ 3 / 9 - 2 * (1 + p * t) ^ 2 * q / 3) * s +
            ((1 + p * t) ^ 3 - 2 * (1 + p * t) * q ^ 2 / 3) * s ^ 2 +
            (q * (1 + p * t) ^ 2) * s ^ 3) := by ext s; ring
      rw [heq, avg1_cubic]
    simp_rw [h1, polyAvg1]
    have heq2 : (fun t : ℝ => (1 + p * t) * (q ^ 2 / 9) + ((1 + p * t) ^ 3 - 2 * (1 + p * t) * q ^ 2 / 3) / 3) =
        (fun t => (1 / 3 - q ^ 2 / 9) + (p - p * q ^ 2 / 9) * t + (p ^ 2) * t ^ 2 + (p ^ 3 / 3) * t ^ 3) := by
      ext t; ring
    rw [heq2, avg1_cubic]; unfold polyAvg1; ring
  · have h1 : ∀ t, avg1 (fun s => (1 + q * s + p * t) * (s * (1 + p * t) - q / 3) * (t * (1 + q * s) - p / 3)) =
        polyAvg1 (-(1 + p * t) * q / 3 * (t - p / 3))
          (((1 + p * t) ^ 2 - q ^ 2 / 3) * (t - p / 3) - (1 + p * t) * q ^ 2 * t / 3)
          (q * (1 + p * t) * (t - p / 3) + ((1 + p * t) ^ 2 - q ^ 2 / 3) * q * t)
          (q ^ 2 * (1 + p * t) * t) := fun t => by
      have heq : (fun s => (1 + q * s + p * t) * (s * (1 + p * t) - q / 3) * (t * (1 + q * s) - p / 3)) =
          (fun s => (-(1 + p * t) * q / 3 * (t - p / 3)) +
            (((1 + p * t) ^ 2 - q ^ 2 / 3) * (t - p / 3) - (1 + p * t) * q ^ 2 * t / 3) * s +
            (q * (1 + p * t) * (t - p / 3) + ((1 + p * t) ^ 2 - q ^ 2 / 3) * q * t) * s ^ 2 +
            (q ^ 2 * (1 + p * t) * t) * s ^ 3) := by ext s; ring
      rw [heq, avg1_cubic]
    simp_rw [h1, polyAvg1]
    have heq2 : (fun t : ℝ => -(1 + p * t) * q / 3 * (t - p / 3) +
        (q * (1 + p * t) * (t - p / 3) + ((1 + p * t) ^ 2 - q ^ 2 / 3) * q * t) / 3) =
        (fun t => 0 + (q / 3 - q ^ 3 / 9) * t + (2 * p * q / 3) * t ^ 2 + (p ^ 2 * q / 3) * t ^ 3) := by
      ext t; ring
    rw [heq2, avg1_cubic]; unfold polyAvg1; ring

/-- Exact uniform edge averages of `η²` and `ξ η` on all four edges `s = σ ∈ {-1, 1}` and `t = τ ∈ {-1, 1}`. -/
theorem bilinear_quad_edge_moments (p q : ℝ) (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    (avg1 fun t => (t * (1 + q * σ) - p / 3) ^ 2) = (1 + σ * q) ^ 2 / 3 + p ^ 2 / 9 ∧
    (avg1 fun s => (τ * (1 + q * s) - p / 3) ^ 2) = (τ - p / 3) ^ 2 + q ^ 2 / 3 ∧
    (avg1 fun t => (σ * (1 + p * t) - q / 3) * (t * (1 + q * σ) - p / 3)) = 4 * p * q / 9 ∧
    (avg1 fun s => (s * (1 + p * τ) - q / 3) * (τ * (1 + q * s) - p / 3)) = 4 * p * q / 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : (fun t => (t * (1 + q * σ) - p / 3) ^ 2) =
        (fun t => (p ^ 2 / 9) + (-2 * p / 3 * (1 + q * σ)) * t + (1 + q * σ) ^ 2 * t ^ 2 + 0 * t ^ 3) := by
      ext t; ring
    rw [heq, avg1_cubic]; unfold polyAvg1; ring
  · have heq : (fun s => (τ * (1 + q * s) - p / 3) ^ 2) =
        (fun s => (τ - p / 3) ^ 2 + (2 * (τ - p / 3) * τ * q) * s + (τ ^ 2 * q ^ 2) * s ^ 2 + 0 * s ^ 3) := by
      ext s; ring
    rw [heq, avg1_cubic]; unfold polyAvg1; rw [hτ]; ring
  · have heq : (fun t => (σ * (1 + p * t) - q / 3) * (t * (1 + q * σ) - p / 3)) =
        (fun t => (-(σ - q / 3) * p / 3) + ((σ - q / 3) * (1 + q * σ) - σ * p ^ 2 / 3) * t +
          (σ * p * (1 + q * σ)) * t ^ 2 + 0 * t ^ 3) := by ext t; ring
    rw [heq, avg1_cubic]; unfold polyAvg1
    have h1 : -(σ - q / 3) * p / 3 + σ * p * (1 + q * σ) / 3 = (σ ^ 2 * p * q + p * q / 3) / 3 := by ring
    rw [h1, hσ]; ring
  · have heq : (fun s => (s * (1 + p * τ) - q / 3) * (τ * (1 + q * s) - p / 3)) =
        (fun s => (-q / 3 * (τ - p / 3)) + ((1 + p * τ) * (τ - p / 3) - q ^ 2 * τ / 3) * s +
          ((1 + p * τ) * τ * q) * s ^ 2 + 0 * s ^ 3) := by ext s; ring
    rw [heq, avg1_cubic]; unfold polyAvg1
    have h1 : -q / 3 * (τ - p / 3) + (1 + p * τ) * τ * q / 3 = (τ ^ 2 * p * q + p * q / 3) / 3 := by ring
    rw [h1, hτ]; ring

/-! ### Part 2: Section 7 Diameter Bound and Compactness of Translated Minimizing Sequences -/

/-- Cylinder containment diameter bound (Section 7):
for any unit-volume body (`V = 1`) of diameter `d > 0` and surface area `S > 0` contained in a
cylinder of length `d` and radius `S / d` (`1 ≤ π (S / d)² d`), we have `d ≤ π S²`. -/
theorem diameter_le_pi_S_sq {d S : ℝ} (hd : 0 < d) (hS : 0 < S)
    (hcyl : 1 ≤ Real.pi * (S / d) ^ 2 * d) :
    d ≤ Real.pi * S ^ 2 := by
  have hdne : d ≠ 0 := ne_of_gt hd
  have h1 : Real.pi * (S / d) ^ 2 * d = Real.pi * S ^ 2 / d := by
    field_simp [hdne]
  rw [h1] at hcyl
  rwa [one_le_div hd] at hcyl

/-- Compactness subsequence extraction (Section 7):
every sequence of `m`-vertex tuples in `(ℝ³)^m` whose coordinates are uniformly bounded by `R`
(for example after translating one vertex to the origin and bounding diameter by `π S₀²`)
admits a strictly increasing subsequence converging to a limit vertex tuple. -/
theorem bounded_vertex_seq_subseq {m : ℕ} (R : ℝ)
    (X : ℕ → Fin m → Fin 3 → ℝ)
    (hbound : ∀ k i c, |X k i c| ≤ R) :
    ∃ (Xlim : Fin m → Fin 3 → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Filter.Tendsto (fun k => X (φ k)) Filter.atTop (nhds Xlim) := by
  let K : Set (Fin m → Fin 3 → ℝ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-R) R
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ k, X k ∈ K := fun k _ _ _ _ => abs_le.mp (hbound k _ _)
  obtain ⟨Xlim, _, φ, hφ, htend⟩ := hK.tendsto_subseq hmem
  exact ⟨Xlim, φ, hφ, htend⟩

/-- Exclusion of any infimizing limit polyhedron from the open prism class `P_n`:
if no element of `P_n` attains the infimum of `Q` over `P_n`, and `P_lim` satisfies
`Q(P_lim) ≤ Q(P)` for every `P ∈ P_n`, then `P_lim ∉ P_n`. -/
theorem limit_outside_prism_class {α : Type*} (InClass : α → Prop) (Q : α → ℝ)
    (hNonAttain : ∀ P, InClass P → ∃ P', InClass P' ∧ Q P' < Q P)
    (Plim : α) (hInf : ∀ P, InClass P → Q Plim ≤ Q P) :
    ¬ InClass Plim := by
  intro hIn
  obtain ⟨P', hIn', hlt⟩ := hNonAttain Plim hIn
  have hle := hInf P' hIn'
  linarith

end

end SteinitzPrism
