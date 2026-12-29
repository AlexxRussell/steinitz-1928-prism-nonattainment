module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Cyclic Side-Coupling Inequality and Exact Correlation Pattern (Steinitz 1928, Section 4)

Proves:
1. The pure-algebraic Lipschitz slope bound `|s₀(p) - s₀(p')| ≤ |p s₀(p) + p' s₀(p')| / 5`
   on `[-1, 1]`, using the exact identity `(5 - (1 - u))² (3 + (1 - u)²) = 64 + 4u² + 6u³ + u⁴`.
2. The exact shared-edge mean-product allocation inequality separating each shared lateral edge
   into decoupled single-side contributions `a₀² ((1 + x)² - y²/3 - 25 L² / 11)`.
3. The explicit Pythagorean unit-vector correlation test giving exact cyclic-averaged correlation
   `-ρ` with `ρ = 1` for `n = 6` (and all even `n ≥ 6`) and `ρ = 7/8` for all `n ≥ 7`.
-/

namespace SteinitzPrism

noncomputable section

open Finset

/-- Weight factor `s₀(p) = √(1 + p²/3)`. -/
noncomputable def s0 (p : ℝ) : ℝ := Real.sqrt (1 + p ^ 2 / 3)

theorem s0_pos (p : ℝ) : 0 < s0 p := by
  unfold s0
  exact Real.sqrt_pos.mpr (by positivity)

theorem s0_sq (p : ℝ) : (s0 p) ^ 2 = 1 + p ^ 2 / 3 := by
  unfold s0
  exact Real.sq_sqrt (by positivity)

theorem s0_neg (p : ℝ) : s0 (-p) = s0 p := by
  unfold s0
  ring_nf

/-- Pure-algebraic monotonicity of `(5 - t) * √(1 + t²/3)` on `[-1, 1]` (zero calculus). -/
private theorem five_sub_mul_s0_anti {q p : ℝ} (_hq : -1 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) :
    (5 - p) * s0 p ≤ (5 - q) * s0 q := by
  have h1 : 0 ≤ (5 - p) * s0 p := mul_nonneg (by linarith) (le_of_lt (s0_pos p))
  have h2 : 0 ≤ (5 - q) * s0 q := mul_nonneg (by linarith) (le_of_lt (s0_pos q))
  have hsq : ((5 - p) * s0 p) ^ 2 ≤ ((5 - q) * s0 q) ^ 2 := by
    rw [mul_pow, mul_pow, s0_sq p, s0_sq q]
    have hp_id : 3 * ((5 - p) ^ 2 * (1 + p ^ 2 / 3)) =
        64 + 4 * (1 - p) ^ 2 + 6 * (1 - p) ^ 3 + (1 - p) ^ 4 := by ring
    have hq_id : 3 * ((5 - q) ^ 2 * (1 + q ^ 2 / 3)) =
        64 + 4 * (1 - q) ^ 2 + 6 * (1 - q) ^ 3 + (1 - q) ^ 4 := by ring
    have hu0 : 0 ≤ 1 - p := by linarith
    have huv : 1 - p ≤ 1 - q := by linarith
    have hv0 : 0 ≤ 1 - q := by linarith
    have h2' : (1 - p) ^ 2 ≤ (1 - q) ^ 2 := by nlinarith
    have h3' : (1 - p) ^ 3 ≤ (1 - q) ^ 3 := by nlinarith
    have h4' : (1 - p) ^ 4 ≤ (1 - q) ^ 4 := by nlinarith
    linarith
  nlinarith

/-- Pure-algebraic monotonicity of `(5 + t) * √(1 + t²/3)` on `[-1, 1]` (zero calculus). -/
private theorem five_add_mul_s0_mono {q p : ℝ} (hq : -1 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) :
    (5 + q) * s0 q ≤ (5 + p) * s0 p := by
  have h := five_sub_mul_s0_anti (q := -p) (p := -q) (by linarith) (by linarith) (by linarith)
  rw [s0_neg, s0_neg] at h
  linarith

/-- Pure-algebraic slope bound `5 |s₀(p) - s₀(p')| ≤ |p s₀(p) + p' s₀(p')|` for all `p, p' ∈ [-1, 1]`. -/
theorem s0_diff_bound {p p' : ℝ} (hp1 : -1 ≤ p) (hp2 : p ≤ 1) (hp'1 : -1 ≤ p') (hp'2 : p' ≤ 1) :
    5 * |s0 p - s0 p'| ≤ |p * s0 p + p' * s0 p'| := by
  let q := -p'
  have hq1 : -1 ≤ q := by linarith
  have hq2 : q ≤ 1 := by linarith
  have hgoal : 5 * |s0 p - s0 q| ≤ |p * s0 p - q * s0 q| := by
    rcases le_total q p with hqp | hpq
    · have hA := five_sub_mul_s0_anti hq1 hqp hp2
      have hB := five_add_mul_s0_mono hq1 hqp hp2
      have h1 : 5 * (s0 p - s0 q) ≤ p * s0 p - q * s0 q := by linarith
      have h2 : -(5 * (s0 p - s0 q)) ≤ p * s0 p - q * s0 q := by linarith
      have h3 : 5 * |s0 p - s0 q| ≤ p * s0 p - q * s0 q := by
        rcases le_total 0 (s0 p - s0 q) with h | h
        · rw [abs_of_nonneg h]; exact h1
        · rw [abs_of_nonpos h]; linarith
      exact h3.trans (le_abs_self _)
    · have hA := five_sub_mul_s0_anti hp1 hpq hq2
      have hB := five_add_mul_s0_mono hp1 hpq hq2
      have h1 : 5 * (s0 q - s0 p) ≤ q * s0 q - p * s0 p := by linarith
      have h2 : -(5 * (s0 q - s0 p)) ≤ q * s0 q - p * s0 p := by linarith
      have h3 : 5 * |s0 p - s0 q| ≤ q * s0 q - p * s0 p := by
        rcases le_total 0 (s0 p - s0 q) with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_nonpos h]; linarith
      calc 5 * |s0 p - s0 q| ≤ q * s0 q - p * s0 p := h3
        _ = -(p * s0 p - q * s0 q) := by ring
        _ ≤ |p * s0 p - q * s0 q| := neg_le_abs _
  have hsq : s0 q = s0 p' := s0_neg p'
  rw [hsq] at hgoal
  have hrhs : p * s0 p - q * s0 p' = p * s0 p + p' * s0 p' := by
    dsimp only [q]; ring
  rw [hrhs] at hgoal
  exact hgoal

/-- Exact Cauchy-Schwarz separation of the shared-edge mean product:
if `|A - A'| ≤ |Y| / 5 + u + u'`, then
`2 A A' - (2/3) Y₀ Y₀'`? More directly,
`(A - A')² ≤ (Y + Y')² / 3 + (25/11) (u² + u'²)`, so
`2 A A' + (2/3) Y Y' ≥ (A² - Y²/3 - (25/11) u²) + (A'² - Y'²/3 - (25/11) u'²)`. -/
theorem edge_product_decouple {A A' Y Y' u u' : ℝ}
    (hdiff : |A - A'| ≤ |Y + Y'| / 5 + u + u') (hu : 0 ≤ u) (hu' : 0 ≤ u') :
    (A ^ 2 - Y ^ 2 / 3 - 25 * u ^ 2 / 11) + (A' ^ 2 - Y' ^ 2 / 3 - 25 * u' ^ 2 / 11) ≤
      2 * A * A' + 2 * Y * Y' / 3 := by
  have hcs : (|Y + Y'| / 5 + u + u') ^ 2 ≤
      (Y + Y') ^ 2 / 3 + 25 * u ^ 2 / 11 + 25 * u' ^ 2 / 11 := by
    have hident :
        ((Y + Y') ^ 2 / 3 + 25 * u ^ 2 / 11 + 25 * u' ^ 2 / 11) -
        (|Y + Y'| / 5 + u + u') ^ 2 =
        (11 * |Y + Y'| - 15 * u) ^ 2 / 825 +
        (11 * |Y + Y'| - 15 * u') ^ 2 / 825 +
        (u - u') ^ 2 := by
      have hsq : |Y + Y'| ^ 2 = (Y + Y') ^ 2 := sq_abs _
      nlinarith
    have hnn : 0 ≤ (11 * |Y + Y'| - 15 * u) ^ 2 / 825 +
        (11 * |Y + Y'| - 15 * u') ^ 2 / 825 + (u - u') ^ 2 := by positivity
    linarith
  have hA : (A - A') ^ 2 ≤ (|Y + Y'| / 5 + u + u') ^ 2 := by
    have hrhs_nn : 0 ≤ |Y + Y'| / 5 + u + u' := by
      have := abs_nonneg (Y + Y'); linarith
    rw [← sq_abs (A - A')]
    nlinarith [abs_nonneg (A - A')]
  linarith

/-- Explicit Pythagorean unit-vector table `u₀, ..., u_{n-1} ∈ ℝ²` for odd `n ≥ 7`. -/
def oddVec (j : ℕ) : ℝ × ℝ :=
  match j with
  | 0 => (1, 0)
  | 1 => (15 / 17, 8 / 17)
  | 2 => (3 / 5, 4 / 5)
  | 3 => (9 / 41, 40 / 41)
  | 4 => (-9 / 41, 40 / 41)
  | 5 => (-3 / 5, 4 / 5)
  | 6 => (-15 / 17, 8 / 17)
  | _ => (-1, 0)

def signedOddVec (j : ℕ) : ℝ × ℝ :=
  let v := oddVec j
  if j % 2 = 0 then v else (-v.1, -v.2)

theorem signedOddVec_norm_sq (j : ℕ) :
    (signedOddVec j).1 ^ 2 + (signedOddVec j).2 ^ 2 = 1 := by
  unfold signedOddVec
  match j with
  | 0 => simp [oddVec]
  | 1 => simp [oddVec]; norm_num
  | 2 => simp [oddVec]; norm_num
  | 3 => simp [oddVec]; norm_num
  | 4 => simp [oddVec]; norm_num
  | 5 => simp [oddVec]; norm_num
  | 6 => simp [oddVec]; norm_num
  | m + 7 =>
    have hodd : oddVec (m + 7) = (-1, 0) := rfl
    rw [hodd]; split_ifs <;> norm_num

/-- Every adjacent cyclic dot product of `signedOddVec` on an odd ring `n ≥ 7` is at most `-7/8`. -/
theorem signedOddVec_adj_dot_le {n : ℕ} (hn7 : 7 ≤ n) (hodd : n % 2 = 1) (j : Fin n) :
    let k : ℕ := (j.val + 1) % n
    (signedOddVec j.val).1 * (signedOddVec k).1 +
    (signedOddVec j.val).2 * (signedOddVec k).2 ≤ -7 / 8 := by
  intro k
  by_cases hwrap : j.val + 1 < n
  · have hk : k = j.val + 1 := Nat.mod_eq_of_lt hwrap
    rw [hk]
    unfold signedOddVec
    match hj : j.val with
    | 0 => simp [oddVec]; norm_num
    | 1 => simp [oddVec]; norm_num
    | 2 => simp [oddVec]; norm_num
    | 3 => simp [oddVec]; norm_num
    | 4 => simp [oddVec]; norm_num
    | 5 => simp [oddVec]; norm_num
    | 6 => simp [oddVec]; norm_num
    | m + 7 =>
      have h1 : oddVec (m + 7) = (-1, 0) := rfl
      have h2 : oddVec (m + 7 + 1) = (-1, 0) := rfl
      by_cases hm : (m + 7) % 2 = 0
      · have hm1 : (m + 7 + 1) % 2 = 1 := by omega
        simp [hm, hm1, h1, h2]; norm_num
      · have hm1 : (m + 7 + 1) % 2 = 0 := by omega
        simp [hm, hm1, h1, h2]; norm_num
  · have hjlast : j.val = n - 1 := by omega
    have hk0 : k = 0 := by
      dsimp only [k]
      rw [show j.val + 1 = n by omega, Nat.mod_self]
    rw [hk0, hjlast]
    have heven : (n - 1) % 2 = 0 := by omega
    unfold signedOddVec
    by_cases hn_eq : n = 7
    · subst hn_eq; simp [oddVec]; norm_num
    · obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 7 := ⟨n - 8, by omega⟩
      rw [hm] at heven ⊢
      have h1 : oddVec (m + 7) = (-1, 0) := rfl
      have h0 : oddVec 0 = (1, 0) := rfl
      simp [heven, h1, h0]; norm_num

/-- For any even `n ≥ 6`, alternating `(-1)^j` has unit square and exact adjacent product `-1`. -/
def altSign (j : ℕ) : ℝ := if j % 2 = 0 then 1 else -1

theorem altSign_sq (j : ℕ) : (altSign j) ^ 2 = 1 := by
  unfold altSign; split_ifs <;> norm_num

theorem altSign_adj_mul {n : ℕ} (heven : n % 2 = 0) (j : Fin n) :
    altSign j.val * altSign ((j.val + 1) % n) = -1 := by
  unfold altSign
  by_cases hwrap : j.val + 1 < n
  · rw [Nat.mod_eq_of_lt hwrap]
    split_ifs <;> first | omega | norm_num
  · have hj : j.val = n - 1 := by omega
    have hk : (j.val + 1) % n = 0 := by rw [show j.val + 1 = n by omega, Nat.mod_self]
    rw [hk, hj]
    have hjodd : (n - 1) % 2 = 1 := by omega
    simp [hjodd]

/-- Convex mixing to exact correlation `-ρ`: given any cyclic ring of unit-norm vectors whose
adjacent cyclic dot products are all `≤ -ρ` (with `0 ≤ ρ`), averaging over all cyclic shifts and
mixing with the diagonal single-face tests achieves unit diagonal and exact adjacent correlation `-ρ`. -/
theorem exact_cyclic_correlation_weights {n : ℕ} (hn : 0 < n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (c : Fin n → ℝ) (hc : ∀ j, c j ≤ -ρ) :
    let cbar := (∑ j : Fin n, c j) / (n : ℝ)
    cbar ≤ -ρ ∧
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * cbar = -ρ := by
  intro cbar
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : ∑ j : Fin n, c j ≤ (n : ℝ) * (-ρ) := by
    calc ∑ j : Fin n, c j ≤ ∑ _j : Fin n, (-ρ) := Finset.sum_le_sum fun j _ => hc j
      _ = (n : ℝ) * (-ρ) := by simp
  have hcbar : cbar ≤ -ρ := by
    dsimp only [cbar]
    rw [div_le_iff₀ hn_pos]
    linarith
  refine ⟨hcbar, ?_⟩
  by_cases hρ0 : ρ = 0
  · refine ⟨0, le_refl 0, by norm_num, by simp [hρ0]⟩
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    have hcbar_neg : cbar < 0 := by linarith
    refine ⟨(-ρ) / cbar, ?_, ?_, ?_⟩
    · exact div_nonneg_of_nonpos (by linarith) (le_of_lt hcbar_neg)
    · rw [div_le_one_of_neg hcbar_neg]; exact hcbar
    · field_simp [ne_of_lt hcbar_neg]

end

end SteinitzPrism
