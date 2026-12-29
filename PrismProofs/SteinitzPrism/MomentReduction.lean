module

public import PrismProofs.SteinitzPrism.Comparators
public import PrismProofs.SteinitzPrism.FaceAlgebra
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Moment Reduction, Global Contradiction, and A Priori Bounds (Steinitz 1928, Sections 2, 5, 6)

Formalizes:
1. `cap_tilt_B_le_four_ninths`: from the middle-third cap centroid bound and unit-ball containment,
   `b ≤ 2/3` and `B = b² ≤ 4/9`.
2. `face_area_le_three_fourths_V` and `H_sq_ge_16_over_27`: from the exact moment identities
   `∑ F_j = 3V`, `∑ F_j N_j = 0`, `∑ F_j N_j N_j^T = V I₃`, every face satisfies `F_i ≤ 3V/4`,
   so whenever `V ≤ 4√3`, `H_i² = (4 / F_i)² ≥ 16/27`.
3. `H_ge_5a_over_7`: from `F_c ≤ 6V/5` and the triangle-area bound `F_i a_i / 2 ≤ F_c / 3`,
   whenever `V ≤ 7`, `H_i = 4 / F_i ≥ 5 a_i / 7`.
4. `global_prism_contradiction_n7` and `global_prism_contradiction_n6`: combining the four global
   moment identities, `I_3 ≤ I_{3,ub}`, cyclic second-variation nonnegativity `∑ F_i J_ρ(θ_i) ≥ 0`,
   the local face inequality, and the `Comparators` bounds yields `False` for all `n ≥ 6`.
-/

namespace SteinitzPrism

noncomputable section

open Finset

/-- Exact algebraic cap-tilt bound: `0 ≤ b`, `b = 0 ∨ 3 b - 2 / b ≤ -1` implies `b ≤ 2/3` and `b² ≤ 4/9`. -/
theorem cap_tilt_B_le_four_ninths {b : ℝ} (hb0 : 0 ≤ b)
    (hmid : b = 0 ∨ 3 * b - 2 / b ≤ -1) :
    b ≤ 2 / 3 ∧ b ^ 2 ≤ 4 / 9 := by
  rcases hmid with rfl | h
  · constructor <;> norm_num
  · by_cases hb_eq : b = 0
    · subst hb_eq; constructor <;> norm_num
    · have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_eq)
      have hmul : 3 * b ^ 2 - 2 ≤ -b := by
        have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hbpos)
        have h2 : (3 * b - 2 / b) * b = 3 * b ^ 2 - 2 := by
          field_simp [ne_of_gt hbpos]
        linarith
      have hfac : (3 * b - 2) * (b + 1) ≤ 0 := by nlinarith
      have hb1 : 0 < b + 1 := by linarith
      have hb_le : b ≤ 2 / 3 := by nlinarith
      exact ⟨hb_le, by nlinarith⟩

/-- Exact Cauchy/moment face-area upper bound:
from `∑ F_j = 3V`, `∑ F_j (N_i · N_j) = 0`, `∑ F_j (N_i · N_j)² = V`, and `F_j ≥ 0`,
every face `i` satisfies `F_i ≤ 3V / 4`. -/
theorem face_area_le_three_fourths_V {m : ℕ} (i : Fin m)
    (F : Fin m → ℝ) (hF : ∀ j, 0 ≤ F j)
    (N : Fin m → Vec3) (hNi : dot3 (N i) (N i) = 1)
    (V : ℝ)
    (hsumF : ∑ j : Fin m, F j = 3 * V)
    (hsum1 : ∑ j : Fin m, F j * dot3 (N i) (N j) = 0)
    (hsum2 : ∑ j : Fin m, F j * (dot3 (N i) (N j)) ^ 2 = V) :
    F i ≤ 3 * V / 4 := by
  have hexpand : ∑ j : Fin m, F j * (1 + 3 * dot3 (N i) (N j)) ^ 2 = 12 * V := by
    have hterm : ∀ j : Fin m,
        F j * (1 + 3 * dot3 (N i) (N j)) ^ 2 =
        F j + 6 * (F j * dot3 (N i) (N j)) + 9 * (F j * (dot3 (N i) (N j)) ^ 2) := fun j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hsingle : F i * (1 + 3 * dot3 (N i) (N i)) ^ 2 ≤
      ∑ j : Fin m, F j * (1 + 3 * dot3 (N i) (N j)) ^ 2 :=
    Finset.single_le_sum (f := fun j => F j * (1 + 3 * dot3 (N i) (N j)) ^ 2)
      (fun j _ => mul_nonneg (hF j) (sq_nonneg _)) (Finset.mem_univ i)
  rw [hNi, hexpand] at hsingle
  linarith

/-- Consequent lower bound `H² = (4/F)² ≥ 16/27` whenever `0 < F ≤ 3V/4` and `V ≤ 4√3`. -/
theorem H_sq_ge_16_over_27 {F V H : ℝ} (hF : 0 < F) (hV0 : 0 ≤ V)
    (hFV : F ≤ 3 * V / 4) (hV : V ≤ 4 * Real.sqrt 3) (hFH : F * H = 4) :
    16 / 27 ≤ H ^ 2 := by
  have hVsq : V ^ 2 ≤ 48 := by
    have h4 : (4 * Real.sqrt 3) ^ 2 = 48 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hFsq : F ^ 2 ≤ 27 := by nlinarith
  have hFsq_pos : 0 < F ^ 2 := sq_pos_of_pos hF
  have hFH2 : F ^ 2 * H ^ 2 = 16 := by nlinarith
  nlinarith

/-- Consequent lower bound `H ≥ 5a/7` from `F a / 2 ≤ F_c / 3`, `F_c ≤ 6V/5`, and `0 < V ≤ 7`. -/
theorem H_ge_5a_over_7 {F V H a Fc : ℝ} (hF : 0 < F) (_hV0 : 0 < V) (hV7 : V ≤ 7)
    (_ha0 : 0 ≤ a) (hFc : Fc ≤ 6 * V / 5) (htri : F * a / 2 ≤ Fc / 3) (hFH : F * H = 4) :
    5 * a / 7 ≤ H := by
  have hFa : F * a ≤ 4 * V / 5 := by linarith
  have hH_mul : F * (5 * a / 7) ≤ F * H := by
    rw [hFH]; linarith
  nlinarith

/-- Master global contradiction lemma:
If a unit-tangent `n`-gonal prism (`n ≥ 1`) satisfies the four global moment identities,
`I_3 ≤ I_{3,ub}` (with `γ < 0`), cyclic second-variation nonnegativity `∑ F_i J_i ≥ 0`,
and the strict local face inequality on every side `i : Fin n`, then `(4 n)² < 3 λ² V²`. -/
theorem global_moment_contradiction_core {n : ℕ} (hn : 0 < n)
    (lam α β γ δ V : ℝ) (hγ : γ ≤ 0) (hlam : 0 ≤ lam) (hV : 0 ≤ V)
    (F H A J I1 I2 I3 I3ub Ic : Fin n → ℝ)
    (hFpos : ∀ i, 0 < F i)
    (hFH : ∀ i, F i * H i = 4)
    (hvol : ∑ i : Fin n, F i * A i = V)
    (hJ : 0 ≤ ∑ i : Fin n, F i * J i)
    (hI1 : ∑ i : Fin n, F i * I1 i = 0)
    (hI2 : ∑ i : Fin n, F i * I2 i = 0)
    (hI3 : ∑ i : Fin n, F i * I3 i = 0)
    (hIc : ∑ i : Fin n, F i * Ic i = 0)
    (hI3_le : ∀ i, I3 i ≤ I3ub i)
    (hlocal : ∀ i, H i / Real.sqrt 3 + J i <
        lam * A i + α * I1 i + β * I2 i + γ * I3ub i + δ * Ic i) :
    (4 * (n : ℝ)) ^ 2 < 3 * (lam * V) ^ 2 := by
  have hface : ∀ i : Fin n,
      F i * (H i / Real.sqrt 3 + J i) <
      F i * (lam * A i + α * I1 i + β * I2 i + γ * I3 i + δ * Ic i) := by
    intro i
    have h1 := hlocal i
    have h2 : γ * I3ub i ≤ γ * I3 i := mul_le_mul_of_nonpos_left (hI3_le i) hγ
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 (by linarith)) (hFpos i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hface i)
  have hLHS : ∑ i : Fin n, F i * (H i / Real.sqrt 3 + J i) =
      4 * (n : ℝ) / Real.sqrt 3 + ∑ i : Fin n, F i * J i := by
    have h1 : ∀ i : Fin n, F i * (H i / Real.sqrt 3 + J i) = 4 / Real.sqrt 3 + F i * J i := by
      intro i
      have hfi := hFH i
      calc F i * (H i / Real.sqrt 3 + J i)
          = (F i * H i) / Real.sqrt 3 + F i * J i := by ring
        _ = 4 / Real.sqrt 3 + F i * J i := by rw [hfi]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hRHS : ∑ i : Fin n, F i * (lam * A i + α * I1 i + β * I2 i + γ * I3 i + δ * Ic i) =
      lam * V := by
    have h1 : ∀ i : Fin n,
        F i * (lam * A i + α * I1 i + β * I2 i + γ * I3 i + δ * Ic i) =
        lam * (F i * A i) + α * (F i * I1 i) + β * (F i * I2 i) +
        γ * (F i * I3 i) + δ * (F i * Ic i) := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hvol, hI1, hI2, hI3, hIc]
    ring
  rw [hLHS, hRHS] at hsum_lt
  have hstrict : 4 * (n : ℝ) / Real.sqrt 3 < lam * V := by linarith
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : 4 * (n : ℝ) < Real.sqrt 3 * (lam * V) := by
    rw [div_lt_iff₀ hs3] at hstrict
    linarith
  have hnn1 : 0 ≤ 4 * (n : ℝ) := by positivity
  have hnn2 : 0 ≤ Real.sqrt 3 * (lam * V) := by positivity
  have hsq : (4 * (n : ℝ)) ^ 2 < (Real.sqrt 3 * (lam * V)) ^ 2 := by nlinarith
  have h3 : (Real.sqrt 3 * (lam * V)) ^ 2 = 3 * (lam * V) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

/-- Complete global contradiction for all `n ≥ 7` using our constant multipliers
`λ = 23/10`, `α = 5/2`, `β = 19/4`, `γ = -1/2`, `δ = 7/6` and the regular comparator `V ≤ 4√3`. -/
theorem global_prism_contradiction_n7 {n : ℕ} (hn7 : 7 ≤ n) {V : ℝ}
    (hV0 : 0 ≤ V) (hV : V ≤ 4 * Real.sqrt 3)
    (F H A J I1 I2 I3 I3ub Ic : Fin n → ℝ)
    (hFpos : ∀ i, 0 < F i) (hFH : ∀ i, F i * H i = 4)
    (hvol : ∑ i : Fin n, F i * A i = V) (hJ : 0 ≤ ∑ i : Fin n, F i * J i)
    (hI1 : ∑ i : Fin n, F i * I1 i = 0) (hI2 : ∑ i : Fin n, F i * I2 i = 0)
    (hI3 : ∑ i : Fin n, F i * I3 i = 0) (hIc : ∑ i : Fin n, F i * Ic i = 0)
    (hI3_le : ∀ i, I3 i ≤ I3ub i)
    (hlocal : ∀ i, H i / Real.sqrt 3 + J i <
        (23 / 10 : ℝ) * A i + (5 / 2 : ℝ) * I1 i + (19 / 4 : ℝ) * I2 i +
        (-1 / 2 : ℝ) * I3ub i + (7 / 6 : ℝ) * Ic i) :
    False := by
  have hlt := global_moment_contradiction_core (by omega : 0 < n)
    (23 / 10) (5 / 2) (19 / 4) (-1 / 2) (7 / 6) V (by norm_num) (by norm_num) hV0
    F H A J I1 I2 I3 I3ub Ic hFpos hFH hvol hJ hI1 hI2 hI3 hIc hI3_le hlocal
  have hcmp := (comparator_n7_arith hn7 hV0 hV).2
  linarith

/-- Complete global contradiction for `n = 6` using our double-zero-drift multipliers
`λ = 401/200`, `α = 29/18 + 4B`, `β = 2`, `γ = -2/3`, `δ = 1/9 + 4B` and the Q20 comparator `V ≤ q20Volume`. -/
theorem global_prism_contradiction_n6 {B V : ℝ}
    (hV0 : 0 ≤ V) (hV : V ≤ q20Volume)
    (F H A J I1 I2 I3 I3ub Ic : Fin 6 → ℝ)
    (hFpos : ∀ i, 0 < F i) (hFH : ∀ i, F i * H i = 4)
    (hvol : ∑ i : Fin 6, F i * A i = V) (hJ : 0 ≤ ∑ i : Fin 6, F i * J i)
    (hI1 : ∑ i : Fin 6, F i * I1 i = 0) (hI2 : ∑ i : Fin 6, F i * I2 i = 0)
    (hI3 : ∑ i : Fin 6, F i * I3 i = 0) (hIc : ∑ i : Fin 6, F i * Ic i = 0)
    (hI3_le : ∀ i, I3 i ≤ I3ub i)
    (hlocal : ∀ i, H i / Real.sqrt 3 + J i <
        (401 / 200 : ℝ) * A i + (29 / 18 + 4 * B) * I1 i + (2 : ℝ) * I2 i +
        (-2 / 3 : ℝ) * I3ub i + (1 / 9 + 4 * B) * Ic i) :
    False := by
  have hlt := global_moment_contradiction_core (by omega : 0 < 6)
    (401 / 200) (29 / 18 + 4 * B) 2 (-2 / 3) (1 / 9 + 4 * B) V (by norm_num) (by norm_num) hV0
    F H A J I1 I2 I3 I3ub Ic hFpos hFH hvol hJ hI1 hI2 hI3 hIc hI3_le hlocal
  have hcmp := comparator_n6_arith
  have hVsq : V ^ 2 ≤ q20Volume ^ 2 := by nlinarith
  have hbound : 3 * ((401 / 200 : ℝ) * V) ^ 2 < 24 ^ 2 := by nlinarith [hcmp.2.2]
  norm_num at hlt
  linarith

end

end SteinitzPrism
