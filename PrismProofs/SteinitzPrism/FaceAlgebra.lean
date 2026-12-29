module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Four Exact Algebraic Identities for Steinitz 1928 Prism Non-Attainment

Formalizes:
1. Degree-2 elimination of `1/(1 - B)`: `Z²/(1 - B) ≤ Z² + B - X²` (exact on `B = 0`).
2. Parametric rational square-root gap: for any `κ > 0`,
   `√(u w - v²) / √3 ≤ (κ u + 3 w / κ)/6 - ((κ u - 3 w / κ)² + 12 v²) / (12 (κ u + 3 w / κ))`.
3. Exact `(d₊, d₋, B)` reparameterization, exact `a₊ = G_{+,n}`, `a₋ = (1-p) G₋` cancellations,
   and the nonsingular `(0, 1)`-corner bound `N_{s-}/b₋ ≤ ((1-q)u + (p/r)w + 2pv)/(1 + q/3)`.
4. Exact 2x2 Schur complement quadratic lower bound for the small-`r` strip.
-/

namespace SteinitzPrism

noncomputable section

/-- **Identity 1:** Exact degree-2 elimination of `1/(1 - B)` (zero loss at `B = 0`). -/
theorem inv_one_sub_B_bound {B X Z : ℝ} (hB1 : B < 1)
    (hunit : X ^ 2 + B * Z ^ 2 / (1 - B) ≤ B) :
    Z ^ 2 / (1 - B) ≤ Z ^ 2 + B - X ^ 2 := by
  have h1mB : 1 - B ≠ 0 := by linarith
  have hsplit : Z ^ 2 / (1 - B) = Z ^ 2 + B * Z ^ 2 / (1 - B) := by
    field_simp [h1mB]
    ring
  linarith

/-- **Identity 2:** Parametric rational upper bound on `√(u w - v²) / √3` for any `κ > 0`.
Eliminates all square roots while preserving exact degree 6 in `(d₊, d₋, B)`. -/
theorem parametric_gap_bound {u w v κ : ℝ}
    (hκ : 0 < κ) (hdet : 0 ≤ u * w - v ^ 2)
    (hS : 0 < κ * u + 3 * w / κ) :
    Real.sqrt (u * w - v ^ 2) / Real.sqrt 3 ≤
      (κ * u + 3 * w / κ) / 6 - ((κ * u - 3 * w / κ) ^ 2 + 12 * v ^ 2) / (12 * (κ * u + 3 * w / κ)) := by
  let S := κ * u + 3 * w / κ
  let Δ := (κ * u - 3 * w / κ) ^ 2 + 12 * v ^ 2
  have hSpos : 0 < S := hS
  have hκne : κ ≠ 0 := ne_of_gt hκ
  have hSne : S ≠ 0 := ne_of_gt hSpos
  have hS2_sub_Δ : S ^ 2 - Δ = 12 * (u * w - v ^ 2) := by
    dsimp only [S, Δ]
    field_simp [hκne]
    ring
  have hRHS_eq : S / 6 - Δ / (12 * S) = (S ^ 2 + 12 * (u * w - v ^ 2)) / (12 * S) := by
    have hΔ : Δ = S ^ 2 - 12 * (u * w - v ^ 2) := by linarith
    rw [hΔ]
    field_simp [hSne]
    ring
  have hRHS_nonneg : 0 ≤ S / 6 - Δ / (12 * S) := by
    rw [hRHS_eq]
    have hnum : 0 ≤ S ^ 2 + 12 * (u * w - v ^ 2) := by nlinarith
    exact div_nonneg hnum (by linarith)
  have hLHS_nonneg : 0 ≤ Real.sqrt (u * w - v ^ 2) / Real.sqrt 3 :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (Real.sqrt (u * w - v ^ 2) / Real.sqrt 3) ^ 2 ≤ (S / 6 - Δ / (12 * S)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hdet, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hRHS_eq]
    have hdiff : ((S ^ 2 + 12 * (u * w - v ^ 2)) / (12 * S)) ^ 2 - (u * w - v ^ 2) / 3 =
        ((S ^ 2 - 12 * (u * w - v ^ 2)) / (12 * S)) ^ 2 := by
      field_simp [hSne]
      ring
    have hnn : 0 ≤ ((S ^ 2 - 12 * (u * w - v ^ 2)) / (12 * S)) ^ 2 := sq_nonneg _
    linarith
  nlinarith

/-- **Identity 3a:** Exact polynomial denominator cancellations `a₊ = G_{+,n}` and `a₋ = (1-p) G₋`. -/
theorem ap_am_exact_cancel (p r : ℝ) :
    let q := (1 - p) * r
    let a := 1 - (p ^ 2 - q ^ 2) / 3
    let Gp_n := (1 + p) * (1 - p / 3) + (1 - p) ^ 2 * r ^ 2 / 3
    let Gm := 1 + p / 3 + (1 - p) * r ^ 2 / 3
    a + 2 * p / 3 = Gp_n ∧ a - 2 * p / 3 = (1 - p) * Gm := by
  constructor <;> ring

/-- **Identity 3b:** Exact `(d₊, d₋, B)` linear-system identities with `s_{gr} = g + r`. -/
theorem reparam_identities {g r u w v wp wm c : ℝ}
    (hwp : wp = w + g ^ 2 * u - 2 * g * v)
    (hwm : wm = w + r ^ 2 * u + 2 * r * v)
    (hc : c = -w + g * r * u + (g - r) * v) :
    let sgr := g + r
    wp + wm + 2 * c = sgr ^ 2 * u ∧
    sgr * (r * wp + g * wm) - g * r * (wp + wm + 2 * c) = sgr ^ 2 * w ∧
    (sgr / 2) * (wm - wp) - ((r - g) / 2) * (wp + wm + 2 * c) = sgr ^ 2 * v ∧
    wp * wm - c ^ 2 = sgr ^ 2 * (u * w - v ^ 2) := by
  subst hwp hwm hc
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Identity 3c:** Exact nonsingular `(0, 1)`-corner bound removing the `b₋ = 0` singularity:
for `p ∈ [0, 1]`, `r ∈ (0, 1]`, `q = (1 - p) r`, `w ≥ 0`, `u w ≥ v²`,
`N_{s-} / b₋ ≤ ((1 - q) u + (p / r) w + 2 p v) / (1 + q / 3)`. -/
theorem Nsm_bm_nonsingular_bound {p r u w v : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hdet : v ^ 2 ≤ u * w)
    (hq_lt : (1 - p) * r < 1) :
    let q := (1 - p) * r
    let Nsm := (1 - q) ^ 2 * u + p ^ 2 * w + 2 * p * (1 - q) * v
    let bm := (1 - q) * (1 + q / 3) + p ^ 2 / 3
    Nsm / bm ≤ ((1 - q) * u + (p / r) * w + 2 * p * v) / (1 + q / 3) := by
  intro q Nsm bm
  have h1mq_pos : 0 < 1 - q := by dsimp only [q]; linarith
  have hq0 : 0 ≤ q := mul_nonneg (by linarith) (le_of_lt hr0)
  have hq3_pos : 0 < 1 + q / 3 := by linarith
  have hbm_ge : (1 - q) * (1 + q / 3) ≤ bm := by
    dsimp only [bm]; nlinarith
  have hbm_pos : 0 < bm := lt_of_lt_of_le (mul_pos h1mq_pos hq3_pos) hbm_ge
  have hNsm_nn : 0 ≤ Nsm := by
    dsimp only [Nsm]
    by_cases hw0 : w = 0
    · have hv0 : v = 0 := by nlinarith
      subst hw0 hv0
      nlinarith
    · have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
      have hsq : 0 ≤ ((1 - q) * v + p * w) ^ 2 + (1 - q) ^ 2 * (u * w - v ^ 2) := by
        nlinarith [sq_nonneg ((1 - q) * v + p * w)]
      have hmul : w * ((1 - q) ^ 2 * u + p ^ 2 * w + 2 * p * (1 - q) * v) =
          ((1 - q) * v + p * w) ^ 2 + (1 - q) ^ 2 * (u * w - v ^ 2) := by ring
      nlinarith
  have h1mq_ge_pr : p * r ≤ 1 - q := by
    dsimp only [q]; nlinarith
  have hrne : r ≠ 0 := ne_of_gt hr0
  have hnum_le : Nsm ≤ (1 - q) * ((1 - q) * u + (p / r) * w + 2 * p * v) := by
    have hdiff : (1 - q) * ((1 - q) * u + (p / r) * w + 2 * p * v) - Nsm =
        (p / r) * (1 - q - p * r) * w := by
      dsimp only [Nsm]
      field_simp [hrne]
      ring
    have hnn : 0 ≤ (p / r) * (1 - q - p * r) * w :=
      mul_nonneg (mul_nonneg (div_nonneg hp0 (le_of_lt hr0)) (by linarith)) hw
    linarith
  calc Nsm / bm
      ≤ Nsm / ((1 - q) * (1 + q / 3)) :=
        div_le_div_of_nonneg_left hNsm_nn (mul_pos h1mq_pos hq3_pos) hbm_ge
    _ ≤ ((1 - q) * ((1 - q) * u + (p / r) * w + 2 * p * v)) / ((1 - q) * (1 + q / 3)) :=
        div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos h1mq_pos hq3_pos))
    _ = ((1 - q) * u + (p / r) * w + 2 * p * v) / (1 + q / 3) := by
        have hne : 1 - q ≠ 0 := ne_of_gt h1mq_pos
        field_simp [hne, ne_of_gt hq3_pos]

/-- **Identity 4:** Exact 2x2 Schur complement quadratic lower bound eliminating `v` first. -/
theorem schur_2x2_ge {Azz Azv Avv Bz Bv C0 z0 v : ℝ} (hAvv : 0 < Avv) :
    (Azz - Azv ^ 2 / Avv) * z0 ^ 2 + (Bz - Azv * Bv / Avv) * z0 + (C0 - Bv ^ 2 / (4 * Avv)) ≤
      Azz * z0 ^ 2 + 2 * Azv * z0 * v + Avv * v ^ 2 + Bz * z0 + Bv * v + C0 := by
  have hne : Avv ≠ 0 := ne_of_gt hAvv
  have hident :
      (Azz * z0 ^ 2 + 2 * Azv * z0 * v + Avv * v ^ 2 + Bz * z0 + Bv * v + C0) -
      ((Azz - Azv ^ 2 / Avv) * z0 ^ 2 + (Bz - Azv * Bv / Avv) * z0 + (C0 - Bv ^ 2 / (4 * Avv))) =
      Avv * (v + (Azv * z0 + Bv / 2) / Avv) ^ 2 := by
    field_simp [hne]
    ring
  have hnn : 0 ≤ Avv * (v + (Azv * z0 + Bv / 2) / Avv) ^ 2 :=
    mul_nonneg (le_of_lt hAvv) (sq_nonneg _)
  linarith

/-- Unconditional quadratic lower bound for the linearized `G` coupling term (zero case split!). -/
theorem linearized_G_bound {d l e0 θ : ℝ} (he0 : 0 < e0) :
    2 * θ * d - 2 * |θ| * l - θ ^ 2 * e0 ≤ (max (|d| - l) 0) ^ 2 / e0 := by
  by_cases hθ0 : θ = 0
  · subst hθ0; simp; exact div_nonneg (sq_nonneg _) (le_of_lt he0)
  · have hpos : 0 < |θ| := abs_pos.mpr hθ0
    have hθd : θ * d ≤ |θ| * |d| := by
      calc θ * d ≤ |θ * d| := le_abs_self _
        _ = |θ| * |d| := abs_mul _ _
    have hstep : 2 * θ * d - 2 * |θ| * l - θ ^ 2 * e0 ≤
        2 * |θ| * (|d| - l) - |θ| ^ 2 * e0 := by
      rw [sq_abs]
      linarith
    have hmax : |d| - l ≤ max (|d| - l) 0 := le_max_left _ _
    have hstep2 : 2 * |θ| * (|d| - l) - |θ| ^ 2 * e0 ≤
        2 * |θ| * max (|d| - l) 0 - |θ| ^ 2 * e0 := by
      have : 2 * |θ| * (|d| - l) ≤ 2 * |θ| * max (|d| - l) 0 :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
      linarith
    have hne : e0 ≠ 0 := ne_of_gt he0
    have hsq : (max (|d| - l) 0) ^ 2 / e0 - (2 * |θ| * max (|d| - l) 0 - |θ| ^ 2 * e0) =
        (max (|d| - l) 0 - |θ| * e0) ^ 2 / e0 := by
      field_simp [hne]; ring
    have hnn : 0 ≤ (max (|d| - l) 0 - |θ| * e0) ^ 2 / e0 :=
      div_nonneg (sq_nonneg _) (le_of_lt he0)
    linarith

end

end SteinitzPrism
