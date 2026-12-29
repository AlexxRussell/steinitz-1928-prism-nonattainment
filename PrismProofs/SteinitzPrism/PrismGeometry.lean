module

public import PrismProofs.SteinitzPrism.Comparators
public import PrismProofs.SteinitzPrism.CyclicCoupling
public import PrismProofs.SteinitzPrism.FaceAlgebra
public import PrismProofs.SteinitzPrism.FaceState
public import PrismProofs.SteinitzPrism.MomentReduction
public import PrismProofs.SteinitzPrism.PlanarAndLimits
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# 3D Convex Prism Geometry, Planar Centroid Bounds, Sign-Invariance, and Cyclic Coupling
# (Steinitz 1928, ALL `n ≥ 6`, Arbitrary Skew and Parallel Caps)

Connects the 3D geometry of an arbitrary unit-insphere-tangent stationary convex `n`-gonal prism
(with NO parallelism assumption: arbitrary `B = (1 + N_+ · N_-)/2 ∈ [0, 1)`) to:
1. Planar convex polygon centroid bounds (`polygon_middle_third_min/max`,
   `concave_centroid_triangle_le_third`), proved from scratch.
2. Cap-tilt bound `b ≤ 2/3, B ≤ 4/9` via unit-ball containment + middle-third centroid theorem.
3. Bilinear side-face geometry, dual-basis determinant `u w - v² = (4/F)²`, tangential cap
   decomposition (`d_±`, `B = X + k_+ k_- (G_+ G_- + c)/2`), unit-normal projection (`hunit`),
   and cap middle-third bounds (`hkp3`, `hkm3`).
4. Sign-normalization invariance `(p, q, v) ↦ (|p|, |q|, sgn(p) sgn(q) v)` for all local face
   quantities and `J_ρ(θ)`.
5. Exact cyclic second-variation decoupling `∑ F_i J_ρ(θ_i) ≥ 0` for `ρ = 7/8` (all `n ≥ 7`)
   and `ρ = 1` (`n = 6`, arbitrary per-face `θ_i`).
6. Derivation of `FaceVars.Feasible` on every side face `i : Fin n` plus all four global moment
   identities (`∑ F_i I_1 = ∑ F_i I_2 = ∑ F_i I_3 = ∑ F_i I_c = 0`) and `V_reg(n) < 4√3` for `n ≥ 7`.
-/

namespace SteinitzPrism

noncomputable section

open Finset MeasureTheory intervalIntegral

/-! ### Part 1: Planar Convex Polygon Centroid & Triangle-Area Lemmas -/

/-- Fan-triangulation middle-third centroid lower bound:
if a convex polygon is triangulated from a vertex achieving `ℓ_min` into triangles of positive
areas `A_j` whose opposite vertices satisfy `ℓ_a j, ℓ_b j ≤ ℓ_max`, then the area-weighted
centroid satisfies `3 ℓ_c - 2 ℓ_max ≤ ℓ_min`. -/
theorem polygon_middle_third_min {m : ℕ} (A ℓa ℓb : Fin m → ℝ)
    (ℓmin ℓmax ℓc : ℝ)
    (hA : ∀ j, 0 ≤ A j) (hS : 0 < ∑ j : Fin m, A j)
    (ha : ∀ j, ℓa j ≤ ℓmax) (hb : ∀ j, ℓb j ≤ ℓmax)
    (hc : ℓc * (∑ j : Fin m, A j) = ∑ j : Fin m, A j * ((ℓmin + ℓa j + ℓb j) / 3)) :
    3 * ℓc - 2 * ℓmax ≤ ℓmin := by
  have hle : ∑ j : Fin m, A j * ((ℓmin + ℓa j + ℓb j) / 3) ≤
      ∑ j : Fin m, A j * ((ℓmin + 2 * ℓmax) / 3) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : (ℓmin + ℓa j + ℓb j) / 3 ≤ (ℓmin + 2 * ℓmax) / 3 := by
      linarith [ha j, hb j]
    exact mul_le_mul_of_nonneg_left h1 (hA j)
  rw [← Finset.sum_mul] at hle
  rw [← hc] at hle
  have hmul : ℓc ≤ (ℓmin + 2 * ℓmax) / 3 := by nlinarith
  linarith

/-- Symmetric middle-third centroid upper bound `ℓ_max ≤ 3 ℓ_c - 2 ℓ_min`. -/
theorem polygon_middle_third_max {m : ℕ} (A ℓa ℓb : Fin m → ℝ)
    (ℓmin ℓmax ℓc : ℝ)
    (hA : ∀ j, 0 ≤ A j) (hS : 0 < ∑ j : Fin m, A j)
    (ha : ∀ j, ℓmin ≤ ℓa j) (hb : ∀ j, ℓmin ≤ ℓb j)
    (hc : ℓc * (∑ j : Fin m, A j) = ∑ j : Fin m, A j * ((ℓmax + ℓa j + ℓb j) / 3)) :
    ℓmax ≤ 3 * ℓc - 2 * ℓmin := by
  have h := polygon_middle_third_min A (fun j => -ℓa j) (fun j => -ℓb j) (-ℓmax) (-ℓmin) (-ℓc)
    hA hS (fun j => by linarith [ha j]) (fun j => by linarith [hb j]) (by
      have hsum : ∑ j : Fin m, A j * ((-ℓmax + -ℓa j + -ℓb j) / 3) =
          -(∑ j : Fin m, A j * ((ℓmax + ℓa j + ℓb j) / 3)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, ← hc]; ring)
  linarith

/-- Exact centroid-edge triangle area bound (`≤ 1/3` of total polygon area):
for any continuous concave nonnegative section-length function `s` on `[0, H]` (`H > 0`),
`3 s(0) ∫_0^H y s(y) dy ≤ 2 (∫_0^H s(y) dy)²`.
Proved cleanly via `t(y) = s(y) - s(0)(1 - y/H)` and the pointwise Chebyshev inequality
`(2H - 3y) (t(y) - (3y/(2H)) t(2H/3)) ≥ 0`. -/
theorem concave_centroid_triangle_le_third {H : ℝ} (hH : 0 < H) (s : ℝ → ℝ)
    (hcont : ContinuousOn s (Set.Icc 0 H))
    (hnn : ∀ y ∈ Set.Icc 0 H, 0 ≤ s y)
    (hconc : ConcaveOn ℝ (Set.Icc 0 H) s) :
    3 * s 0 * (∫ y in (0 : ℝ)..H, y * s y) ≤ 2 * (∫ y in (0 : ℝ)..H, s y) ^ 2 := by
  let t : ℝ → ℝ := fun y => s y - s 0 * (1 - y / H)
  have hHne : H ≠ 0 := ne_of_gt hH
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 H := ⟨le_refl 0, le_of_lt hH⟩
  have hH_mem : H ∈ Set.Icc 0 H := ⟨le_of_lt hH, le_refl H⟩
  have ht_nn : ∀ y ∈ Set.Icc 0 H, 0 ≤ t y := by
    intro y hy
    have ha : 0 ≤ 1 - y / H := by
      have : y / H ≤ 1 := (div_le_one hH).mpr hy.2
      linarith
    have hb : 0 ≤ y / H := div_nonneg hy.1 (le_of_lt hH)
    have hab : (1 - y / H) + y / H = 1 := by ring
    have hc := hconc.2 h0_mem hH_mem ha hb hab
    simp only [smul_eq_mul] at hc
    have hpt : (1 - y / H) * 0 + y / H * H = y := by field_simp [hHne]; ring
    rw [hpt] at hc
    have hsH : 0 ≤ s H := hnn H hH_mem
    dsimp only [t]
    nlinarith
  have hm_mem : 2 * H / 3 ∈ Set.Icc 0 H := ⟨by positivity, by linarith⟩
  have hcheb : ∀ y ∈ Set.Icc 0 H,
      0 ≤ (2 * H - 3 * y) * (t y - 3 * y / (2 * H) * t (2 * H / 3)) := by
    intro y hy
    rcases le_total y (2 * H / 3) with hle | hge
    · have hfac : 0 ≤ 2 * H - 3 * y := by linarith
      have ha : 0 ≤ 1 - 3 * y / (2 * H) := by
        have : 3 * y / (2 * H) ≤ 1 := (div_le_one (by positivity : 0 < 2 * H)).mpr (by linarith)
        linarith
      have hb : 0 ≤ 3 * y / (2 * H) := div_nonneg (by linarith [hy.1]) (by linarith)
      have hab : (1 - 3 * y / (2 * H)) + 3 * y / (2 * H) = 1 := by ring
      have hc := hconc.2 h0_mem hm_mem ha hb hab
      simp only [smul_eq_mul] at hc
      have hpt : (1 - 3 * y / (2 * H)) * 0 + 3 * y / (2 * H) * (2 * H / 3) = y := by
        field_simp [hHne]; ring
      rw [hpt] at hc
      have ht_ge : 3 * y / (2 * H) * t (2 * H / 3) ≤ t y := by
        dsimp only [t]
        have hlin : (1 - 3 * y / (2 * H)) * s 0 + 3 * y / (2 * H) * (s 0 * (1 - 2 * H / 3 / H)) =
            s 0 * (1 - y / H) := by field_simp [hHne]; ring
        linarith
      exact mul_nonneg hfac (by linarith)
    · have hfac : 2 * H - 3 * y ≤ 0 := by linarith
      by_cases hy0 : y = 0
      · linarith
      have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      have ha : 0 ≤ 1 - 2 * H / (3 * y) := by
        have : 2 * H / (3 * y) ≤ 1 := (div_le_one (by positivity : 0 < 3 * y)).mpr (by linarith)
        linarith
      have hb : 0 ≤ 2 * H / (3 * y) := by positivity
      have hab : (1 - 2 * H / (3 * y)) + 2 * H / (3 * y) = 1 := by ring
      have hc := hconc.2 h0_mem hy ha hb hab
      simp only [smul_eq_mul] at hc
      have hpt : (1 - 2 * H / (3 * y)) * 0 + 2 * H / (3 * y) * y = 2 * H / 3 := by
        field_simp [ne_of_gt hypos]; ring
      rw [hpt] at hc
      have hlin : (1 - 2 * H / (3 * y)) * s 0 + 2 * H / (3 * y) * (s 0 * (1 - y / H)) =
          s 0 * (1 - 2 * H / 3 / H) := by field_simp [hHne, ne_of_gt hypos]; ring
      have ht_le_raw : 2 * H / (3 * y) * t y ≤ t (2 * H / 3) := by
        dsimp only [t]; linarith
      have hmul := mul_le_mul_of_nonneg_left ht_le_raw (by positivity : 0 ≤ 3 * y / (2 * H))
      have hcancel : 3 * y / (2 * H) * (2 * H / (3 * y) * t y) = t y := by
        field_simp [hHne, ne_of_gt hypos]
      rw [hcancel] at hmul
      exact mul_nonneg_of_nonpos_of_nonpos hfac (by linarith)
  have ht_cont : ContinuousOn t (Set.Icc 0 H) :=
    hcont.sub (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.div_const H)))
  have hiu : Set.uIcc 0 H = Set.Icc 0 H := Set.uIcc_of_le (le_of_lt hH)
  have hint_t : IntervalIntegrable t volume 0 H :=
    ht_cont.intervalIntegrable_of_Icc (le_of_lt hH)
  have hint_yt : IntervalIntegrable (fun y => y * t y) volume 0 H :=
    (continuousOn_id.mul ht_cont).intervalIntegrable_of_Icc (le_of_lt hH)
  have hint_s : IntervalIntegrable s volume 0 H :=
    hcont.intervalIntegrable_of_Icc (le_of_lt hH)
  have hint_lin : IntervalIntegrable (fun y => s 0 * (1 - y / H)) volume 0 H :=
    (continuous_const.mul (continuous_const.sub (continuous_id.div_const H))).intervalIntegrable 0 H
  have hint_ylin : IntervalIntegrable (fun y => y * (s 0 * (1 - y / H))) volume 0 H :=
    (continuous_id.mul (continuous_const.mul (continuous_const.sub (continuous_id.div_const H)))).intervalIntegrable 0 H
  have hT_nn : 0 ≤ ∫ y in (0 : ℝ)..H, t y :=
    intervalIntegral.integral_nonneg (le_of_lt hH) ht_nn
  have hcheb_int : 0 ≤ ∫ y in (0 : ℝ)..H, (2 * H - 3 * y) * (t y - 3 * y / (2 * H) * t (2 * H / 3)) :=
    intervalIntegral.integral_nonneg (le_of_lt hH) hcheb
  have hpoly_zero : ∫ y in (0 : ℝ)..H, (2 * H - 3 * y) * (3 * y / (2 * H) * t (2 * H / 3)) = 0 := by
    have hrew : (fun y : ℝ => (2 * H - 3 * y) * (3 * y / (2 * H) * t (2 * H / 3))) =
        (fun y : ℝ => (3 * t (2 * H / 3)) * y + (-9 * t (2 * H / 3) / (2 * H)) * y ^ 2) := by
      ext y; field_simp [hHne]; ring
    have hi1 : IntervalIntegrable (fun y : ℝ => (3 * t (2 * H / 3)) * y) volume 0 H :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 H
    have hi2 : IntervalIntegrable (fun y : ℝ => (-9 * t (2 * H / 3) / (2 * H)) * y ^ 2) volume 0 H :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 H
    rw [hrew, integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have i1 : ∫ y in (0 : ℝ)..H, y = H ^ 2 / 2 := by rw [integral_id]; ring
    have i2 : ∫ y in (0 : ℝ)..H, y ^ 2 = H ^ 3 / 3 := by
      rw [integral_pow]; ring
    rw [i1, i2]; field_simp [hHne]; ring
  have hcheb_split : ∫ y in (0 : ℝ)..H, (2 * H - 3 * y) * (t y - 3 * y / (2 * H) * t (2 * H / 3)) =
      2 * H * (∫ y in (0 : ℝ)..H, t y) - 3 * (∫ y in (0 : ℝ)..H, y * t y) := by
    have hrew : (fun y : ℝ => (2 * H - 3 * y) * (t y - 3 * y / (2 * H) * t (2 * H / 3))) =
        (fun y : ℝ => (2 * H * t y - 3 * (y * t y)) - (2 * H - 3 * y) * (3 * y / (2 * H) * t (2 * H / 3))) := by
      ext y; ring
    have hpoly_int : IntervalIntegrable (fun y : ℝ => (2 * H - 3 * y) * (3 * y / (2 * H) * t (2 * H / 3))) volume 0 H :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul
        (((continuous_const.mul continuous_id).div_const _).mul continuous_const)).intervalIntegrable 0 H
    rw [hrew, integral_sub ((hint_t.const_mul (2 * H)).sub (hint_yt.const_mul 3)) hpoly_int,
      hpoly_zero, sub_zero, integral_sub (hint_t.const_mul (2 * H)) (hint_yt.const_mul 3),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h2HT : 3 * (∫ y in (0 : ℝ)..H, y * t y) ≤ 2 * H * (∫ y in (0 : ℝ)..H, t y) := by
    linarith
  have hIs : ∫ y in (0 : ℝ)..H, s y = s 0 * H / 2 + ∫ y in (0 : ℝ)..H, t y := by
    have hs_eq : (fun y => s y) = (fun y => s 0 * (1 - y / H) + t y) := by
      ext y; dsimp only [t]; ring
    rw [hs_eq, integral_add hint_lin hint_t]
    have hlin_val : ∫ y in (0 : ℝ)..H, s 0 * (1 - y / H) = s 0 * H / 2 := by
      have h1 : (fun y : ℝ => s 0 * (1 - y / H)) = (fun y => s 0 + (-s 0 / H) * y) := by
        ext y; field_simp [hHne]; ring
      have hi_lin : IntervalIntegrable (fun y : ℝ => (-s 0 / H) * y) volume 0 H :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 H
      rw [h1, integral_add intervalIntegrable_const hi_lin,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      have i1 : ∫ y in (0 : ℝ)..H, y = H ^ 2 / 2 := by rw [integral_id]; ring
      rw [i1]; simp only [smul_eq_mul]; field_simp [hHne]; ring
    rw [hlin_val]
  have hIys : ∫ y in (0 : ℝ)..H, y * s y = s 0 * H ^ 2 / 6 + ∫ y in (0 : ℝ)..H, y * t y := by
    have hys_eq : (fun y => y * s y) = (fun y => y * (s 0 * (1 - y / H)) + y * t y) := by
      ext y; dsimp only [t]; ring
    rw [hys_eq, integral_add hint_ylin hint_yt]
    have hylin_val : ∫ y in (0 : ℝ)..H, y * (s 0 * (1 - y / H)) = s 0 * H ^ 2 / 6 := by
      have h1 : (fun y : ℝ => y * (s 0 * (1 - y / H))) = (fun y => s 0 * y + (-s 0 / H) * y ^ 2) := by
        ext y; field_simp [hHne]; ring
      have hi1 : IntervalIntegrable (fun y : ℝ => s 0 * y) volume 0 H :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 H
      have hi2 : IntervalIntegrable (fun y : ℝ => (-s 0 / H) * y ^ 2) volume 0 H :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 H
      rw [h1, integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have i1 : ∫ y in (0 : ℝ)..H, y = H ^ 2 / 2 := by rw [integral_id]; ring
      have i2 : ∫ y in (0 : ℝ)..H, y ^ 2 = H ^ 3 / 3 := by
        rw [integral_pow]; ring
      rw [i1, i2]; field_simp [hHne]; ring
    rw [hylin_val]
  rw [hIs, hIys]
  have hs0 : 0 ≤ s 0 := hnn 0 h0_mem
  nlinarith [sq_nonneg (∫ y in (0 : ℝ)..H, t y)]

/-! ### Part 2: Exact 3D Vector, Dual-Basis, and Cap-Frame Geometry -/

/-- Exact 3D Lagrange identity `|e|² |f|² - (e · f)² = |e × f|²`. -/
theorem lagrange_vec3 (e f : Vec3) :
    dot3 e e * dot3 f f - (dot3 e f) ^ 2 = dot3 (cross3 e f) (cross3 e f) := by
  unfold dot3 cross3; ring

/-- Exact 3D Binet-Cauchy identity `(a · c)(b · d) - (a · d)(b · c) = (a × b) · (c × d)`. -/
theorem binet_cauchy_vec3 (a b c d : Vec3) :
    dot3 a c * dot3 b d - dot3 a d * dot3 b c = dot3 (cross3 a b) (cross3 c d) := by
  unfold dot3 cross3; ring

/-- Dual-basis Gram determinant identity in any plane `N^⊥` (`|N| = 1`):
if `e, f, U, V ⊥ N` with `e · U = 1`, `e · V = 0`, `f · U = 0`, `f · V = 1`, then
`((e · e)(f · f) - (e · f)²) * |U × V|² = 1`. -/
theorem dual_basis_gram_det {N e f U V : Vec3} (hN : dot3 N N = 1)
    (heN : dot3 e N = 0) (hfN : dot3 f N = 0) (hUN : dot3 U N = 0) (hVN : dot3 V N = 0)
    (heU : dot3 e U = 1) (heV : dot3 e V = 0) (hfU : dot3 f U = 0) (hfV : dot3 f V = 1) :
    (dot3 e e * dot3 f f - (dot3 e f) ^ 2) * dot3 (cross3 U V) (cross3 U V) = 1 := by
  have hbc := binet_cauchy_vec3 e f U V
  rw [heU, hfV, heV, hfU] at hbc
  have hdot1 : dot3 (cross3 e f) (cross3 U V) = 1 := by linarith
  -- Both `e × f` and `U × V` are collinear with unit normal `N`, so `(a·b)² = |a|² |b|²`!
  have hcol : ∀ a b : Vec3, dot3 a N = 0 → dot3 b N = 0 →
      cross3 a b = (det3 N a b * N.1, det3 N a b * N.2.1, det3 N a b * N.2.2) := by
    intro a b ha hb
    unfold dot3 at hN ha hb
    unfold det3
    unfold dot3 cross3
    rcases N with ⟨nx, ny, nz⟩; rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩
    dsimp only at ha hb hN ⊢
    ext
    · have hid : (nx * (ay * bz - az * by_) + ny * (az * bx - ax * bz) + nz * (ax * by_ - ay * bx)) * nx -
          (ay * bz - az * by_) * (nx * nx + ny * ny + nz * nz) =
          -(bz * ny - by_ * nz) * (ax * nx + ay * ny + az * nz) +
          (az * ny - ay * nz) * (bx * nx + by_ * ny + bz * nz) := by ring
      rw [hN, ha, hb] at hid; linarith
    · have hid : (nx * (ay * bz - az * by_) + ny * (az * bx - ax * bz) + nz * (ax * by_ - ay * bx)) * ny -
          (az * bx - ax * bz) * (nx * nx + ny * ny + nz * nz) =
          -(bx * nz - bz * nx) * (ax * nx + ay * ny + az * nz) +
          (ax * nz - az * nx) * (bx * nx + by_ * ny + bz * nz) := by ring
      rw [hN, ha, hb] at hid; linarith
    · have hid : (nx * (ay * bz - az * by_) + ny * (az * bx - ax * bz) + nz * (ax * by_ - ay * bx)) * nz -
          (ax * by_ - ay * bx) * (nx * nx + ny * ny + nz * nz) =
          -(by_ * nx - bx * ny) * (ax * nx + ay * ny + az * nz) +
          (ay * nx - ax * ny) * (bx * nx + by_ * ny + bz * nz) := by ring
      rw [hN, ha, hb] at hid; linarith
  have hef := hcol e f heN hfN
  have hUV := hcol U V hUN hVN
  rw [lagrange_vec3 e f, hef, hUV]
  rw [hef, hUV] at hdot1
  have hmul : ∀ α β : ℝ,
      dot3 (α * N.1, α * N.2.1, α * N.2.2) (β * N.1, β * N.2.1, β * N.2.2) = α * β := by
    intro α β
    unfold dot3 at hN ⊢
    have h1 : (α * N.1) * (β * N.1) + (α * N.2.1) * (β * N.2.1) + (α * N.2.2) * (β * N.2.2) =
        α * β * (N.1 * N.1 + N.2.1 * N.2.1 + N.2.2 * N.2.2) := by ring
    rw [h1, hN, mul_one]
  rw [hmul, hmul] at ⊢
  rw [hmul] at hdot1
  have hsq : (det3 N e f * det3 N U V) ^ 2 = 1 := by rw [hdot1]; norm_num
  linarith [show det3 N e f * det3 N e f * (det3 N U V * det3 N U V) =
      (det3 N e f * det3 N U V) ^ 2 by ring]

/-- Exact unit-normal projection inequality `X² + B Z² / (1 - B) ≤ B` in the cap frame
`C_+ = b e₁ + √(1-B) e₃`, `C_- = b e₁ - √(1-B) e₃` (`b² = B < 1`), valid for BOTH skew (`b > 0`)
and parallel (`b = 0`) caps. -/
theorem cap_frame_unit_normal_bound {B b c : ℝ} (_hB0 : 0 ≤ B) (hB1 : B < 1)
    (hb : b ^ 2 = B) (hc : c ^ 2 = 1 - B)
    {Nx Nz X Z : ℝ} (hnorm : Nx ^ 2 + Nz ^ 2 ≤ 1)
    (hX : X = b * Nx) (hZ : Z = c * Nz) :
    X ^ 2 + B * Z ^ 2 / (1 - B) ≤ B := by
  have h1mB : 0 < 1 - B := by linarith
  have hZ2 : Z ^ 2 / (1 - B) = Nz ^ 2 := by
    rw [hZ, mul_pow, hc]; field_simp [ne_of_gt h1mB]
  rw [hX, mul_pow, hb, mul_div_assoc, hZ2]
  nlinarith

/-- Exact tangential cap-plane identities on a side face:
from `C_τ = (1 - d_τ) N + k_τ l_τ` (`|C_τ| = |N| = 1`, `l_τ ⊥ N`, `d_τ = k_τ G_τ`, `G_τ > 0`, `d_τ > 0`),
proves `d_τ = 2 G_τ² / (G_τ² + |l_τ|²)` and `B = X + k_+ k_- (G_+ G_- + c) / 2`. -/
theorem cap_tangential_identities {d G k lsq : ℝ} (hG : 0 < G) (hd : 0 < d)
    (hk : d = k * G) (hunit : (1 - d) ^ 2 + k ^ 2 * lsq = 1) :
    d = 2 * G ^ 2 / (G ^ 2 + lsq) := by
  have hGne : G ≠ 0 := ne_of_gt hG
  have hk_eq : k = d / G := by rw [hk]; field_simp [hGne]
  have h1 : d * (d * (G ^ 2 + lsq) - 2 * G ^ 2) = 0 := by
    rw [hk_eq] at hunit
    have hmul : d * (d * (G ^ 2 + lsq) - 2 * G ^ 2) = ((1 - d) ^ 2 + (d / G) ^ 2 * lsq - 1) * G ^ 2 := by
      field_simp [hGne]; ring
    rw [hmul, hunit]; ring
  have h2 : d * (G ^ 2 + lsq) = 2 * G ^ 2 := by
    rcases mul_eq_zero.mp h1 with h0 | h0
    · linarith
    · linarith
  have hpos : 0 < G ^ 2 + lsq := by nlinarith
  rw [eq_div_iff (ne_of_gt hpos)]
  exact h2

theorem cap_dot_B_identity {B dp dm kp km Gp Gm X c : ℝ}
    (hdp : dp = kp * Gp) (hdm : dm = km * Gm)
    (hX : X = 1 - (dp + dm) / 2)
    (hdot : (1 - dp) * (1 - dm) + kp * km * c = 2 * B - 1) :
    B = X + kp * km * (Gp * Gm + c) / 2 := by
  linarith [show (1 - dp) * (1 - dm) = 2 * X - 1 + kp * km * (Gp * Gm) by rw [hX, hdp, hdm]; ring]

/-! ### Part 3: Sign-Normalization Invariance (`|p|, |q|`) and Cyclic Edge Allocation -/

/-- Normalize signed bilinear face parameters `(p, q, u, w, v, B)` (`|p| + |q| < 1`) into a
canonical `FaceVars` with `p' = |p| ≥ 0`, `r' = |q| / (1 - |p|) ∈ [0, 1)`, and
`v' = sgn(p) sgn(q) v`. -/
def signOf (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem signOf_sq (x : ℝ) : (signOf x) ^ 2 = 1 := by
  unfold signOf; split_ifs <;> norm_num

theorem signOf_mul_self (x : ℝ) : signOf x * x = |x| := by
  unfold signOf
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · push Not at h; rw [abs_of_neg h]; ring

/-- Exact algebraic expansion of the decoupled shared-edge second-variation contribution on a
canonical (`p ≥ 0, q ≥ 0`) side face, matching `FaceVars.J_rho` identically. -/
theorem side_edge_alloc_eq (f : FaceVars) (ρ θ : ℝ) :
    let x_p := f.q + f.p * θ
    let x_m := -(f.q + f.p * θ)
    let y_p := f.p + (f.q - 3) * θ
    let y_m := f.p + (f.q + 3) * θ
    let L_p := f.q + (f.p + (3 - f.q) / 5) * |θ|
    let L_m := f.q + (f.p + (3 + f.q) / 5) * |θ|
    (1 + f.p ^ 2 / 3) / 12 *
      (6 * (f.Qtt + 2 * θ * (f.T0 / 6) + θ ^ 2 * f.Qss) -
       ρ / 2 * (f.Ap * ((1 + x_p) ^ 2 - y_p ^ 2 / 3 - 25 * L_p ^ 2 / 11) +
                f.Am * ((1 + x_m) ^ 2 - y_m ^ 2 / 3 - 25 * L_m ^ 2 / 11))) =
      f.J_rho ρ θ := by
  dsimp only
  unfold FaceVars.J_rho FaceVars.Cstar FaceVars.dc FaceVars.lc FaceVars.e0
    FaceVars.M0 FaceVars.D0 muM_q
  have hLp : (f.q + (f.p + (3 - f.q) / 5) * |θ|) ^ 2 =
      f.q ^ 2 + 2 * f.q * (f.p + (3 - f.q) / 5) * |θ| + (f.p + (3 - f.q) / 5) ^ 2 * θ ^ 2 := by
    rw [add_sq, mul_pow, sq_abs]; ring
  have hLm : (f.q + (f.p + (3 + f.q) / 5) * |θ|) ^ 2 =
      f.q ^ 2 + 2 * f.q * (f.p + (3 + f.q) / 5) * |θ| + (f.p + (3 + f.q) / 5) ^ 2 * θ ^ 2 := by
    rw [add_sq, mul_pow, sq_abs]; ring
  rw [hLp, hLm]
  ring

/-- Arbitrary signed bilinear side-face parameters `(p, q, u, w, v, B)` (NO sign assumption on `p, q`). -/
structure SignedFaceVars where
  p : ℝ
  q : ℝ
  u : ℝ
  w : ℝ
  v : ℝ
  B : ℝ

namespace SignedFaceVars

def a (sf : SignedFaceVars) : ℝ := a_q sf.p sf.q
def A (sf : SignedFaceVars) : ℝ := A_q sf.p sf.q
def gp (sf : SignedFaceVars) : ℝ := 1 - sf.p / 3 + sf.q ^ 2 / (3 * (1 + sf.p))
def gm (sf : SignedFaceVars) : ℝ := 1 + sf.p / 3 + sf.q ^ 2 / (3 * (1 - sf.p))
def wp (sf : SignedFaceVars) : ℝ :=
  sf.w + (sf.q / (1 + sf.p)) ^ 2 * sf.u - 2 * (sf.q / (1 + sf.p)) * sf.v
def wm (sf : SignedFaceVars) : ℝ :=
  sf.w + (sf.q / (1 - sf.p)) ^ 2 * sf.u + 2 * (sf.q / (1 - sf.p)) * sf.v
def c (sf : SignedFaceVars) : ℝ :=
  -sf.w + (sf.q ^ 2 / (1 - sf.p ^ 2)) * sf.u + (sf.q / (1 + sf.p) - sf.q / (1 - sf.p)) * sf.v

def dp (sf : SignedFaceVars) : ℝ := 2 * sf.gp ^ 2 / (sf.gp ^ 2 + sf.wp)
def dm (sf : SignedFaceVars) : ℝ := 2 * sf.gm ^ 2 / (sf.gm ^ 2 + sf.wm)
def X (sf : SignedFaceVars) : ℝ := 1 - (sf.dp + sf.dm) / 2
def Z (sf : SignedFaceVars) : ℝ := (sf.dm - sf.dp) / 2
def kp (sf : SignedFaceVars) : ℝ := sf.dp / sf.gp
def km (sf : SignedFaceVars) : ℝ := sf.dm / sf.gm
def k (sf : SignedFaceVars) : ℝ := (sf.kp + sf.km) / 2
def m (sf : SignedFaceVars) : ℝ := (sf.km - sf.kp) / 2

def Nsp (sf : SignedFaceVars) : ℝ := (1 + sf.q) ^ 2 * sf.u + sf.p ^ 2 * sf.w - 2 * sf.p * (1 + sf.q) * sf.v
def Nsm (sf : SignedFaceVars) : ℝ := (1 - sf.q) ^ 2 * sf.u + sf.p ^ 2 * sf.w + 2 * sf.p * (1 - sf.q) * sf.v
def Ntp (sf : SignedFaceVars) : ℝ := (1 + sf.p) ^ 2 * sf.w + sf.q ^ 2 * sf.u - 2 * sf.q * (1 + sf.p) * sf.v
def Ntm (sf : SignedFaceVars) : ℝ := (1 - sf.p) ^ 2 * sf.w + sf.q ^ 2 * sf.u + 2 * sf.q * (1 - sf.p) * sf.v

def Mt (sf : SignedFaceVars) : ℝ :=
  (sf.Nsp / bp sf.p sf.q * ((1 + sf.q) ^ 2 / 3 + sf.p ^ 2 / 9) +
   sf.Nsm / bm sf.p sf.q * ((1 - sf.q) ^ 2 / 3 + sf.p ^ 2 / 9) +
   sf.Ntp / ap sf.p sf.q * ((1 - sf.p / 3) ^ 2 + sf.q ^ 2 / 3) +
   sf.Ntm / am sf.p sf.q * ((-1 - sf.p / 3) ^ 2 + sf.q ^ 2 / 3)) / 4

def Ms (sf : SignedFaceVars) : ℝ :=
  (sf.Nsp / bp sf.p sf.q * ((1 - sf.q / 3) ^ 2 + sf.p ^ 2 / 3) +
   sf.Nsm / bm sf.p sf.q * ((-1 - sf.q / 3) ^ 2 + sf.p ^ 2 / 3) +
   sf.Ntp / ap sf.p sf.q * ((1 + sf.p) ^ 2 / 3 + sf.q ^ 2 / 9) +
   sf.Ntm / am sf.p sf.q * ((1 - sf.p) ^ 2 / 3 + sf.q ^ 2 / 9)) / 4

def Qtt (sf : SignedFaceVars) : ℝ := sf.w + 2 * ((1 + sf.q ^ 2) / 3 - sf.p ^ 2 / 9) - sf.Mt
def Qss (sf : SignedFaceVars) : ℝ := sf.u + 2 * ((1 + sf.p ^ 2) / 3 - sf.q ^ 2 / 9) - sf.Ms

def L0 (sf : SignedFaceVars) : ℝ :=
  (sf.Nsp / bp sf.p sf.q + sf.Nsm / bm sf.p sf.q + sf.Ntp / ap sf.p sf.q + sf.Ntm / am sf.p sf.q) / 4

def T0 (sf : SignedFaceVars) : ℝ := 6 * sf.v + 8 * sf.p * sf.q / 3 * (1 - sf.L0)

def Ap (sf : SignedFaceVars) : ℝ := bp sf.p sf.q + sf.Nsp / bp sf.p sf.q
def Am (sf : SignedFaceVars) : ℝ := bm sf.p sf.q + sf.Nsm / bm sf.p sf.q

def I1 (sf : SignedFaceVars) : ℝ := sf.X + sf.B * sf.a / 2
def I2 (sf : SignedFaceVars) : ℝ := sf.X ^ 2 - sf.B * sf.A + sf.B ^ 2 * sf.a / 2
def I3 (sf : SignedFaceVars) : ℝ := sf.Z ^ 2 / (1 - sf.B) + (sf.q ^ 2 - sf.p ^ 2) / 9 - sf.B * sf.a / 2
def I3ub (sf : SignedFaceVars) : ℝ := sf.Z ^ 2 + sf.B - sf.X ^ 2 + (sf.q ^ 2 - sf.p ^ 2) / 9 - sf.B * sf.a / 2
def Ic (sf : SignedFaceVars) : ℝ := sf.a * (sf.k - 1 + sf.B) + 2 * sf.p * sf.m / 3

/-- Signed lateral-edge decoupled quadratic expression `E_σ(θ)` (`σ ∈ {+1, -1}`). -/
def edgeE (sf : SignedFaceVars) (σ θ : ℝ) : ℝ :=
  let x := σ * (sf.q + sf.p * θ)
  let y := sf.p + (sf.q - 3 * σ) * θ
  let L := |sf.q| + (|sf.p| + |sf.q - 3 * σ| / 5) * |θ|
  (1 + x) ^ 2 - y ^ 2 / 3 - 25 * L ^ 2 / 11

/-- Canonical sign normalization `(p, q, v) ↦ (|p|, |q|, sgn(p) sgn(q) v)` into `FaceVars`. -/
def toFaceVars (sf : SignedFaceVars) : FaceVars where
  p := |sf.p|
  r := |sf.q| / (1 - |sf.p|)
  u := sf.u
  w := sf.w
  v := signOf sf.p * signOf sf.q * sf.v
  B := sf.B

theorem toFaceVars_q (sf : SignedFaceVars) (hpq : |sf.p| + |sf.q| < 1) :
    sf.toFaceVars.q = |sf.q| := by
  have h1p : 1 - |sf.p| ≠ 0 := by linarith [abs_nonneg sf.q]
  unfold FaceVars.q toFaceVars
  dsimp only
  field_simp [h1p]

theorem toFaceVars_g (sf : SignedFaceVars) (hpq : |sf.p| + |sf.q| < 1) :
    sf.toFaceVars.g = |sf.q| / (1 + |sf.p|) := by
  have h1p : 1 - |sf.p| ≠ 0 := by linarith [abs_nonneg sf.q]
  unfold FaceVars.g toFaceVars
  dsimp only
  field_simp [h1p]

/-- Sign-normalization invariance for the cap quantities (`X, Z², Ic, kp, km, gp*gm+c`). -/
theorem toFaceVars_cap_eq (sf : SignedFaceVars) (hpq : |sf.p| + |sf.q| < 1) :
    let f := sf.toFaceVars
    f.X = sf.X ∧ f.Z ^ 2 = sf.Z ^ 2 ∧ f.Ic = sf.Ic ∧
    f.kp * f.km * (f.gp * f.gm + f.c) = sf.kp * sf.km * (sf.gp * sf.gm + sf.c) ∧
    ((0 ≤ sf.p ∧ f.kp = sf.kp ∧ f.km = sf.km) ∨
     (sf.p < 0 ∧ f.kp = sf.km ∧ f.km = sf.kp)) := by
  intro f
  have hq_eq : f.q = |sf.q| := toFaceVars_q sf hpq
  have hg_eq : f.g = |sf.q| / (1 + |sf.p|) := toFaceVars_g sf hpq
  have hr_eq : f.r = |sf.q| / (1 - |sf.p|) := rfl
  have hp_eq : f.p = |sf.p| := rfl
  have hu_eq : f.u = sf.u := rfl
  have hw_eq : f.w = sf.w := rfl
  have hB_eq : f.B = sf.B := rfl
  have hp1 : |sf.p| < 1 := by linarith [abs_nonneg sf.q]
  have h1pp : 1 + sf.p ≠ 0 := by linarith [(abs_lt.mp hp1).1]
  have h1mp : 1 - sf.p ≠ 0 := by linarith [(abs_lt.mp hp1).2]
  have h1pp2 : 1 - sf.p ^ 2 ≠ 0 := by
    intro h; have hsq : sf.p ^ 2 = 1 := by linarith
    have hab : |sf.p| ^ 2 = 1 := by rw [sq_abs]; exact hsq
    nlinarith [abs_nonneg sf.p]
  have h_a : f.a = sf.a := by
    unfold FaceVars.a SignedFaceVars.a a_q; rw [hp_eq, hq_eq, sq_abs, sq_abs]
  by_cases hp : 0 ≤ sf.p <;> by_cases hq : 0 ≤ sf.q
  · have hsp : signOf sf.p = 1 := by unfold signOf; simp [hp]
    have hsq : signOf sf.q = 1 := by unfold signOf; simp [hq]
    have hfp : f.p = sf.p := by rw [hp_eq, abs_of_nonneg hp]
    have hfq : f.q = sf.q := by rw [hq_eq, abs_of_nonneg hq]
    have hfv : f.v = sf.v := by change signOf sf.p * signOf sf.q * sf.v = sf.v; rw [hsp, hsq]; ring
    have hfg : f.g = sf.q / (1 + sf.p) := by rw [hg_eq, abs_of_nonneg hp, abs_of_nonneg hq]
    have hfr : f.r = sf.q / (1 - sf.p) := by rw [hr_eq, abs_of_nonneg hp, abs_of_nonneg hq]
    have hgp : f.gp = sf.gp := by
      unfold FaceVars.gp SignedFaceVars.gp; rw [hfp, hfq, hfg]; field_simp [h1pp]
    have hgm : f.gm = sf.gm := by
      unfold FaceVars.gm SignedFaceVars.gm; rw [hfp, hfq, hfr]; field_simp [h1mp]
    have hwp : f.wp = sf.wp := by
      unfold FaceVars.wp SignedFaceVars.wp; rw [hu_eq, hw_eq, hfv, hfg]
    have hwm : f.wm = sf.wm := by
      unfold FaceVars.wm SignedFaceVars.wm; rw [hu_eq, hw_eq, hfv, hfr]
    have hc : f.c = sf.c := by
      unfold FaceVars.c FaceVars.j SignedFaceVars.c
      rw [hu_eq, hw_eq, hfv, hfg, hfr]; field_simp [h1pp, h1mp, h1pp2]; ring
    have hdp : f.dp = sf.dp := by unfold FaceVars.dp SignedFaceVars.dp; rw [hgp, hwp]
    have hdm : f.dm = sf.dm := by unfold FaceVars.dm SignedFaceVars.dm; rw [hgm, hwm]
    have hkp : f.kp = sf.kp := by unfold FaceVars.kp SignedFaceVars.kp; rw [hdp, hgp]
    have hkm : f.km = sf.km := by unfold FaceVars.km SignedFaceVars.km; rw [hdm, hgm]
    refine ⟨by unfold FaceVars.X SignedFaceVars.X; rw [hdp, hdm],
            by unfold FaceVars.Z SignedFaceVars.Z; rw [hdp, hdm],
            by unfold FaceVars.Ic FaceVars.k FaceVars.m SignedFaceVars.Ic SignedFaceVars.k SignedFaceVars.m
               rw [h_a, hfp, hkp, hkm, hB_eq],
            by rw [hkp, hkm, hgp, hgm, hc], Or.inl ⟨hp, hkp, hkm⟩⟩
  · push Not at hq
    have hsp : signOf sf.p = 1 := by unfold signOf; simp [hp]
    have hsq : signOf sf.q = -1 := by unfold signOf; simp [not_le.mpr hq]
    have hfp : f.p = sf.p := by rw [hp_eq, abs_of_nonneg hp]
    have hfq : f.q = -sf.q := by rw [hq_eq, abs_of_neg hq]
    have hfv : f.v = -sf.v := by change signOf sf.p * signOf sf.q * sf.v = -sf.v; rw [hsp, hsq]; ring
    have hfg : f.g = -sf.q / (1 + sf.p) := by rw [hg_eq, abs_of_nonneg hp, abs_of_neg hq]
    have hfr : f.r = -sf.q / (1 - sf.p) := by rw [hr_eq, abs_of_nonneg hp, abs_of_neg hq]
    have hgp : f.gp = sf.gp := by
      unfold FaceVars.gp SignedFaceVars.gp; rw [hfp, hfq, hfg]; field_simp [h1pp]
    have hgm : f.gm = sf.gm := by
      unfold FaceVars.gm SignedFaceVars.gm; rw [hfp, hfq, hfr]; field_simp [h1mp]
    have hwp : f.wp = sf.wp := by
      unfold FaceVars.wp SignedFaceVars.wp; rw [hu_eq, hw_eq, hfv, hfg]; ring
    have hwm : f.wm = sf.wm := by
      unfold FaceVars.wm SignedFaceVars.wm; rw [hu_eq, hw_eq, hfv, hfr]; ring
    have hc : f.c = sf.c := by
      unfold FaceVars.c FaceVars.j SignedFaceVars.c
      rw [hu_eq, hw_eq, hfv, hfg, hfr]; field_simp [h1pp, h1mp, h1pp2]; ring
    have hdp : f.dp = sf.dp := by unfold FaceVars.dp SignedFaceVars.dp; rw [hgp, hwp]
    have hdm : f.dm = sf.dm := by unfold FaceVars.dm SignedFaceVars.dm; rw [hgm, hwm]
    have hkp : f.kp = sf.kp := by unfold FaceVars.kp SignedFaceVars.kp; rw [hdp, hgp]
    have hkm : f.km = sf.km := by unfold FaceVars.km SignedFaceVars.km; rw [hdm, hgm]
    refine ⟨by unfold FaceVars.X SignedFaceVars.X; rw [hdp, hdm],
            by unfold FaceVars.Z SignedFaceVars.Z; rw [hdp, hdm],
            by unfold FaceVars.Ic FaceVars.k FaceVars.m SignedFaceVars.Ic SignedFaceVars.k SignedFaceVars.m
               rw [h_a, hfp, hkp, hkm, hB_eq],
            by rw [hkp, hkm, hgp, hgm, hc], Or.inl ⟨hp, hkp, hkm⟩⟩
  · push Not at hp
    have hsp : signOf sf.p = -1 := by unfold signOf; simp [not_le.mpr hp]
    have hsq : signOf sf.q = 1 := by unfold signOf; simp [hq]
    have hfp : f.p = -sf.p := by rw [hp_eq, abs_of_neg hp]
    have hfq : f.q = sf.q := by rw [hq_eq, abs_of_nonneg hq]
    have hfv : f.v = -sf.v := by change signOf sf.p * signOf sf.q * sf.v = -sf.v; rw [hsp, hsq]; ring
    have hfg : f.g = sf.q / (1 - sf.p) := by rw [hg_eq, abs_of_neg hp, abs_of_nonneg hq]; ring
    have hfr : f.r = sf.q / (1 + sf.p) := by rw [hr_eq, abs_of_neg hp, abs_of_nonneg hq]; ring
    have hgp : f.gp = sf.gm := by
      unfold FaceVars.gp SignedFaceVars.gm; rw [hfp, hfq, hfg]; field_simp [h1mp]; ring
    have hgm : f.gm = sf.gp := by
      unfold FaceVars.gm SignedFaceVars.gp; rw [hfp, hfq, hfr]; field_simp [h1pp]; ring
    have hwp : f.wp = sf.wm := by
      unfold FaceVars.wp SignedFaceVars.wm; rw [hu_eq, hw_eq, hfv, hfg]; ring
    have hwm : f.wm = sf.wp := by
      unfold FaceVars.wm SignedFaceVars.wp; rw [hu_eq, hw_eq, hfv, hfr]; ring
    have hc : f.c = sf.c := by
      unfold FaceVars.c FaceVars.j SignedFaceVars.c
      rw [hu_eq, hw_eq, hfv, hfg, hfr]; field_simp [h1pp, h1mp, h1pp2]; ring
    have hdp : f.dp = sf.dm := by unfold FaceVars.dp SignedFaceVars.dm; rw [hgp, hwp]
    have hdm : f.dm = sf.dp := by unfold FaceVars.dm SignedFaceVars.dp; rw [hgm, hwm]
    have hkp : f.kp = sf.km := by unfold FaceVars.kp SignedFaceVars.km; rw [hdp, hgp]
    have hkm : f.km = sf.kp := by unfold FaceVars.km SignedFaceVars.kp; rw [hdm, hgm]
    refine ⟨by unfold FaceVars.X SignedFaceVars.X; rw [hdp, hdm]; ring,
            by unfold FaceVars.Z SignedFaceVars.Z; rw [hdp, hdm]; ring,
            by unfold FaceVars.Ic FaceVars.k FaceVars.m SignedFaceVars.Ic SignedFaceVars.k SignedFaceVars.m
               rw [h_a, hfp, hkp, hkm, hB_eq]; ring,
            by rw [hkp, hkm, hgp, hgm, hc]; ring, Or.inr ⟨hp, hkp, hkm⟩⟩
  · push Not at hp hq
    have hsp : signOf sf.p = -1 := by unfold signOf; simp [not_le.mpr hp]
    have hsq : signOf sf.q = -1 := by unfold signOf; simp [not_le.mpr hq]
    have hfp : f.p = -sf.p := by rw [hp_eq, abs_of_neg hp]
    have hfq : f.q = -sf.q := by rw [hq_eq, abs_of_neg hq]
    have hfv : f.v = sf.v := by change signOf sf.p * signOf sf.q * sf.v = sf.v; rw [hsp, hsq]; ring
    have hfg : f.g = -sf.q / (1 - sf.p) := by rw [hg_eq, abs_of_neg hp, abs_of_neg hq]; ring
    have hfr : f.r = -sf.q / (1 + sf.p) := by rw [hr_eq, abs_of_neg hp, abs_of_neg hq]; ring
    have hgp : f.gp = sf.gm := by
      unfold FaceVars.gp SignedFaceVars.gm; rw [hfp, hfq, hfg]; field_simp [h1mp]; ring
    have hgm : f.gm = sf.gp := by
      unfold FaceVars.gm SignedFaceVars.gp; rw [hfp, hfq, hfr]; field_simp [h1pp]; ring
    have hwp : f.wp = sf.wm := by
      unfold FaceVars.wp SignedFaceVars.wm; rw [hu_eq, hw_eq, hfv, hfg]; ring
    have hwm : f.wm = sf.wp := by
      unfold FaceVars.wm SignedFaceVars.wp; rw [hu_eq, hw_eq, hfv, hfr]; ring
    have hc : f.c = sf.c := by
      unfold FaceVars.c FaceVars.j SignedFaceVars.c
      rw [hu_eq, hw_eq, hfv, hfg, hfr]; field_simp [h1pp, h1mp, h1pp2]; ring
    have hdp : f.dp = sf.dm := by unfold FaceVars.dp SignedFaceVars.dm; rw [hgp, hwp]
    have hdm : f.dm = sf.dp := by unfold FaceVars.dm SignedFaceVars.dp; rw [hgm, hwm]
    have hkp : f.kp = sf.km := by unfold FaceVars.kp SignedFaceVars.km; rw [hdp, hgp]
    have hkm : f.km = sf.kp := by unfold FaceVars.km SignedFaceVars.kp; rw [hdm, hgm]
    refine ⟨by unfold FaceVars.X SignedFaceVars.X; rw [hdp, hdm]; ring,
            by unfold FaceVars.Z SignedFaceVars.Z; rw [hdp, hdm]; ring,
            by unfold FaceVars.Ic FaceVars.k FaceVars.m SignedFaceVars.Ic SignedFaceVars.k SignedFaceVars.m
               rw [h_a, hfp, hkp, hkm, hB_eq]; ring,
            by rw [hkp, hkm, hgp, hgm, hc]; ring, Or.inr ⟨hp, hkp, hkm⟩⟩

/-- Sign-normalization invariance for the second-variation quadratics (`Qtt, Qss, T0, edgeE, J_ρ`). -/
theorem toFaceVars_quad_eq (sf : SignedFaceVars) (hpq : |sf.p| + |sf.q| < 1) (ρ θ : ℝ) :
    let f := sf.toFaceVars
    let eps := signOf sf.p * signOf sf.q
    f.Qtt = sf.Qtt ∧ f.Qss = sf.Qss ∧ f.T0 = eps * sf.T0 ∧
    (1 + sf.p ^ 2 / 3) / 12 *
      (6 * (sf.Qtt + 2 * θ * (sf.T0 / 6) + θ ^ 2 * sf.Qss) -
       ρ / 2 * (sf.Ap * sf.edgeE 1 θ + sf.Am * sf.edgeE (-1) θ)) =
      f.J_rho ρ (eps * θ) := by
  intro f eps
  have hq_eq : f.q = |sf.q| := toFaceVars_q sf hpq
  have hp_eq : f.p = |sf.p| := rfl
  have hu_eq : f.u = sf.u := rfl
  have hw_eq : f.w = sf.w := rfl
  have hv_eq : f.v = eps * sf.v := rfl
  have hq1 : |sf.q| < 1 := by linarith [abs_nonneg sf.p]
  have hq3m : |sf.q - 3 * 1| = 3 - sf.q := by
    rw [abs_of_neg (by linarith [(abs_lt.mp hq1).2])]; ring
  have hq3p : |sf.q - 3 * (-1)| = 3 + sf.q := by
    rw [abs_of_pos (by linarith [(abs_lt.mp hq1).1])]; ring
  have heps2 : eps ^ 2 = 1 := by
    dsimp only [eps]; rw [mul_pow, signOf_sq, signOf_sq]; norm_num
  have hcore : f.Qtt = sf.Qtt ∧ f.Qss = sf.Qss ∧ f.T0 = eps * sf.T0 ∧
      sf.Ap * sf.edgeE 1 θ + sf.Am * sf.edgeE (-1) θ =
        f.Ap * ((1 + (f.q + f.p * (eps * θ))) ^ 2 - (f.p + (f.q - 3) * (eps * θ)) ^ 2 / 3 -
          25 * (f.q + (f.p + (3 - f.q) / 5) * |eps * θ|) ^ 2 / 11) +
        f.Am * ((1 + -(f.q + f.p * (eps * θ))) ^ 2 - (f.p + (f.q + 3) * (eps * θ)) ^ 2 / 3 -
          25 * (f.q + (f.p + (3 + f.q) / 5) * |eps * θ|) ^ 2 / 11) := by
    by_cases hp : 0 ≤ sf.p <;> by_cases hq : 0 ≤ sf.q
    · have hsp : signOf sf.p = 1 := by unfold signOf; simp [hp]
      have hsq : signOf sf.q = 1 := by unfold signOf; simp [hq]
      have heps1 : eps = 1 := by dsimp only [eps]; rw [hsp, hsq]; norm_num
      have hap : |sf.p| = sf.p := abs_of_nonneg hp
      have haq : |sf.q| = sf.q := abs_of_nonneg hq
      have hfp : f.p = sf.p := by rw [hp_eq, hap]
      have hfq : f.q = sf.q := by rw [hq_eq, haq]
      have hfv : f.v = sf.v := by rw [hv_eq, heps1, one_mul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold FaceVars.Qtt FaceVars.Mt FaceVars.Nsp FaceVars.Nsm FaceVars.Ntp FaceVars.Ntm
          SignedFaceVars.Qtt SignedFaceVars.Mt SignedFaceVars.Nsp SignedFaceVars.Nsm
          SignedFaceVars.Ntp SignedFaceVars.Ntm
        rw [hfp, hfq, hu_eq, hw_eq, hfv]
      · unfold FaceVars.Qss FaceVars.Ms FaceVars.Nsp FaceVars.Nsm FaceVars.Ntp FaceVars.Ntm
          SignedFaceVars.Qss SignedFaceVars.Ms SignedFaceVars.Nsp SignedFaceVars.Nsm
          SignedFaceVars.Ntp SignedFaceVars.Ntm
        rw [hfp, hfq, hu_eq, hw_eq, hfv]
      · unfold FaceVars.T0 FaceVars.L0 FaceVars.Nsp FaceVars.Nsm FaceVars.Ntp FaceVars.Ntm
          SignedFaceVars.T0 SignedFaceVars.L0 SignedFaceVars.Nsp SignedFaceVars.Nsm
          SignedFaceVars.Ntp SignedFaceVars.Ntm
        rw [hfp, hfq, hu_eq, hw_eq, hfv, heps1, one_mul]
      · have hAp : f.Ap = sf.Ap := by
          unfold FaceVars.Ap FaceVars.Nsp SignedFaceVars.Ap SignedFaceVars.Nsp
          rw [hfp, hfq, hu_eq, hw_eq, hfv]
        have hAm : f.Am = sf.Am := by
          unfold FaceVars.Am FaceVars.Nsm SignedFaceVars.Am SignedFaceVars.Nsm
          rw [hfp, hfq, hu_eq, hw_eq, hfv]
        unfold SignedFaceVars.edgeE
        rw [hAp, hAm, hfp, hfq, hap, haq, heps1, one_mul, hq3m, hq3p]; ring
    · push Not at hq
      have hsp : signOf sf.p = 1 := by unfold signOf; simp [hp]
      have hsq : signOf sf.q = -1 := by unfold signOf; simp [not_le.mpr hq]
      have heps1 : eps = -1 := by dsimp only [eps]; rw [hsp, hsq]; norm_num
      have hap : |sf.p| = sf.p := abs_of_nonneg hp
      have haq : |sf.q| = -sf.q := abs_of_neg hq
      have hfp : f.p = sf.p := by rw [hp_eq, hap]
      have hfq : f.q = -sf.q := by rw [hq_eq, haq]
      have hfv : f.v = -sf.v := by rw [hv_eq, heps1]; ring
      have hbp_swap : bp sf.p (-sf.q) = bm sf.p sf.q ∧ bm sf.p (-sf.q) = bp sf.p sf.q := by
        unfold bp bm; constructor <;> ring
      have hap_eq : ap sf.p (-sf.q) = ap sf.p sf.q ∧ am sf.p (-sf.q) = am sf.p sf.q := by
        unfold ap am a_q; constructor <;> ring
      have hNsp_swap : f.Nsp = sf.Nsm ∧ f.Nsm = sf.Nsp ∧ f.Ntp = sf.Ntp ∧ f.Ntm = sf.Ntm := by
        unfold FaceVars.Nsp FaceVars.Nsm FaceVars.Ntp FaceVars.Ntm
          SignedFaceVars.Nsp SignedFaceVars.Nsm SignedFaceVars.Ntp SignedFaceVars.Ntm
        rw [hfp, hfq, hu_eq, hw_eq, hfv]; refine ⟨by ring, by ring, by ring, by ring⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold FaceVars.Qtt FaceVars.Mt SignedFaceVars.Qtt SignedFaceVars.Mt
        rw [hNsp_swap.1, hNsp_swap.2.1, hNsp_swap.2.2.1, hNsp_swap.2.2.2, hfp, hfq, hw_eq,
          hbp_swap.1, hbp_swap.2, hap_eq.1, hap_eq.2]; ring
      · unfold FaceVars.Qss FaceVars.Ms SignedFaceVars.Qss SignedFaceVars.Ms
        rw [hNsp_swap.1, hNsp_swap.2.1, hNsp_swap.2.2.1, hNsp_swap.2.2.2, hfp, hfq, hu_eq,
          hbp_swap.1, hbp_swap.2, hap_eq.1, hap_eq.2]; ring
      · unfold FaceVars.T0 FaceVars.L0 SignedFaceVars.T0 SignedFaceVars.L0
        rw [hNsp_swap.1, hNsp_swap.2.1, hNsp_swap.2.2.1, hNsp_swap.2.2.2, hfp, hfq, hfv, heps1,
          hbp_swap.1, hbp_swap.2, hap_eq.1, hap_eq.2]; ring
      · have hAp : f.Ap = sf.Am := by
          unfold FaceVars.Ap SignedFaceVars.Am; rw [hfp, hfq, hbp_swap.1, hNsp_swap.1]
        have hAm : f.Am = sf.Ap := by
          unfold FaceVars.Am SignedFaceVars.Ap; rw [hfp, hfq, hbp_swap.2, hNsp_swap.2.1]
        unfold SignedFaceVars.edgeE
        rw [hAp, hAm, hfp, hfq, hap, haq, heps1, hq3m, hq3p,
          show |-1 * θ| = |θ| by rw [abs_mul]; norm_num]; ring
    · push Not at hp
      have hsp : signOf sf.p = -1 := by unfold signOf; simp [not_le.mpr hp]
      have hsq : signOf sf.q = 1 := by unfold signOf; simp [hq]
      have heps1 : eps = -1 := by dsimp only [eps]; rw [hsp, hsq]; norm_num
      have hap : |sf.p| = -sf.p := abs_of_neg hp
      have haq : |sf.q| = sf.q := abs_of_nonneg hq
      have hfp : f.p = -sf.p := by rw [hp_eq, hap]
      have hfq : f.q = sf.q := by rw [hq_eq, haq]
      have hfv : f.v = -sf.v := by rw [hv_eq, heps1]; ring
      have hbp_eq : bp (-sf.p) sf.q = bp sf.p sf.q ∧ bm (-sf.p) sf.q = bm sf.p sf.q := by
        unfold bp bm; constructor <;> ring
      have hap_swap : ap (-sf.p) sf.q = am sf.p sf.q ∧ am (-sf.p) sf.q = ap sf.p sf.q := by
        unfold ap am a_q; constructor <;> ring
      have hN_swap : f.Nsp = sf.Nsp ∧ f.Nsm = sf.Nsm ∧ f.Ntp = sf.Ntm ∧ f.Ntm = sf.Ntp := by
        unfold FaceVars.Nsp FaceVars.Nsm FaceVars.Ntp FaceVars.Ntm
          SignedFaceVars.Nsp SignedFaceVars.Nsm SignedFaceVars.Ntp SignedFaceVars.Ntm
        rw [hfp, hfq, hu_eq, hw_eq, hfv]; refine ⟨by ring, by ring, by ring, by ring⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold FaceVars.Qtt FaceVars.Mt SignedFaceVars.Qtt SignedFaceVars.Mt
        rw [hN_swap.1, hN_swap.2.1, hN_swap.2.2.1, hN_swap.2.2.2, hfp, hfq, hw_eq,
          hbp_eq.1, hbp_eq.2, hap_swap.1, hap_swap.2]; ring
      · unfold FaceVars.Qss FaceVars.Ms SignedFaceVars.Qss SignedFaceVars.Ms
        rw [hN_swap.1, hN_swap.2.1, hN_swap.2.2.1, hN_swap.2.2.2, hfp, hfq, hu_eq,
          hbp_eq.1, hbp_eq.2, hap_swap.1, hap_swap.2]; ring
      · unfold FaceVars.T0 FaceVars.L0 SignedFaceVars.T0 SignedFaceVars.L0
        rw [hN_swap.1, hN_swap.2.1, hN_swap.2.2.1, hN_swap.2.2.2, hfp, hfq, hfv, heps1,
          hbp_eq.1, hbp_eq.2, hap_swap.1, hap_swap.2]; ring
      · have hAp : f.Ap = sf.Ap := by
          unfold FaceVars.Ap SignedFaceVars.Ap; rw [hfp, hfq, hbp_eq.1, hN_swap.1]
        have hAm : f.Am = sf.Am := by
          unfold FaceVars.Am SignedFaceVars.Am; rw [hfp, hfq, hbp_eq.2, hN_swap.2.1]
        unfold SignedFaceVars.edgeE
        rw [hAp, hAm, hfp, hfq, hap, haq, heps1, hq3m, hq3p,
          show |-1 * θ| = |θ| by rw [abs_mul]; norm_num]; ring
    · push Not at hp hq
      have hsp : signOf sf.p = -1 := by unfold signOf; simp [not_le.mpr hp]
      have hsq : signOf sf.q = -1 := by unfold signOf; simp [not_le.mpr hq]
      have heps1 : eps = 1 := by dsimp only [eps]; rw [hsp, hsq]; norm_num
      have hap : |sf.p| = -sf.p := abs_of_neg hp
      have haq : |sf.q| = -sf.q := abs_of_neg hq
      have hfp : f.p = -sf.p := by rw [hp_eq, hap]
      have hfq : f.q = -sf.q := by rw [hq_eq, haq]
      have hfv : f.v = sf.v := by rw [hv_eq, heps1, one_mul]
      have hbp_swap : bp (-sf.p) (-sf.q) = bm sf.p sf.q ∧ bm (-sf.p) (-sf.q) = bp sf.p sf.q := by
        unfold bp bm; constructor <;> ring
      have hap_swap : ap (-sf.p) (-sf.q) = am sf.p sf.q ∧ am (-sf.p) (-sf.q) = ap sf.p sf.q := by
        unfold ap am a_q; constructor <;> ring
      have hN_swap : f.Nsp = sf.Nsm ∧ f.Nsm = sf.Nsp ∧ f.Ntp = sf.Ntm ∧ f.Ntm = sf.Ntp := by
        unfold FaceVars.Nsp FaceVars.Nsm FaceVars.Ntp FaceVars.Ntm
          SignedFaceVars.Nsp SignedFaceVars.Nsm SignedFaceVars.Ntp SignedFaceVars.Ntm
        rw [hfp, hfq, hu_eq, hw_eq, hfv]; refine ⟨by ring, by ring, by ring, by ring⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold FaceVars.Qtt FaceVars.Mt SignedFaceVars.Qtt SignedFaceVars.Mt
        rw [hN_swap.1, hN_swap.2.1, hN_swap.2.2.1, hN_swap.2.2.2, hfp, hfq, hw_eq,
          hbp_swap.1, hbp_swap.2, hap_swap.1, hap_swap.2]; ring
      · unfold FaceVars.Qss FaceVars.Ms SignedFaceVars.Qss SignedFaceVars.Ms
        rw [hN_swap.1, hN_swap.2.1, hN_swap.2.2.1, hN_swap.2.2.2, hfp, hfq, hu_eq,
          hbp_swap.1, hbp_swap.2, hap_swap.1, hap_swap.2]; ring
      · unfold FaceVars.T0 FaceVars.L0 SignedFaceVars.T0 SignedFaceVars.L0
        rw [hN_swap.1, hN_swap.2.1, hN_swap.2.2.1, hN_swap.2.2.2, hfp, hfq, hfv, heps1,
          hbp_swap.1, hbp_swap.2, hap_swap.1, hap_swap.2]; ring
      · have hAp : f.Ap = sf.Am := by
          unfold FaceVars.Ap SignedFaceVars.Am; rw [hfp, hfq, hbp_swap.1, hN_swap.1]
        have hAm : f.Am = sf.Ap := by
          unfold FaceVars.Am SignedFaceVars.Ap; rw [hfp, hfq, hbp_swap.2, hN_swap.2.1]
        unfold SignedFaceVars.edgeE
        rw [hAp, hAm, hfp, hfq, hap, haq, heps1, one_mul, hq3m, hq3p]; ring
  rcases hcore with ⟨hQtt, hQss, hT0, hEsum⟩
  have hJ : (1 + sf.p ^ 2 / 3) / 12 *
      (6 * (sf.Qtt + 2 * θ * (sf.T0 / 6) + θ ^ 2 * sf.Qss) -
       ρ / 2 * (sf.Ap * sf.edgeE 1 θ + sf.Am * sf.edgeE (-1) θ)) = f.J_rho ρ (eps * θ) := by
    rw [← side_edge_alloc_eq f ρ (eps * θ), hEsum, hQtt, hQss, hT0]
    have hp2 : f.p ^ 2 = sf.p ^ 2 := by rw [hp_eq, sq_abs]
    rw [hp2]
    have hθ1 : 2 * (eps * θ) * (eps * sf.T0 / 6) = 2 * θ * (sf.T0 / 6) := by
      have h1 : eps * eps = 1 := by rw [← sq, heps2]
      calc 2 * (eps * θ) * (eps * sf.T0 / 6) = (eps * eps) * (2 * θ * (sf.T0 / 6)) := by ring
        _ = 2 * θ * (sf.T0 / 6) := by rw [h1, one_mul]
    have hθ2 : (eps * θ) ^ 2 = θ ^ 2 := by rw [mul_pow, heps2, one_mul]
    rw [hθ1, hθ2]
  exact ⟨hQtt, hQss, hT0, hJ⟩

/-- Complete sign-normalization invariance combining cap and second-variation parts. -/
theorem toFaceVars_invariance (sf : SignedFaceVars) (hpq : |sf.p| + |sf.q| < 1) (ρ θ : ℝ) :
    let f := sf.toFaceVars
    let eps := signOf sf.p * signOf sf.q
    f.a = sf.a ∧ f.A = sf.A ∧
    f.u * f.w - f.v ^ 2 = sf.u * sf.w - sf.v ^ 2 ∧
    f.Qtt = sf.Qtt ∧ f.Qss = sf.Qss ∧ f.T0 = eps * sf.T0 ∧
    f.X = sf.X ∧ f.Z ^ 2 = sf.Z ^ 2 ∧
    f.I1 = sf.I1 ∧ f.I2 = sf.I2 ∧ f.I3ub = sf.I3ub ∧ f.Ic = sf.Ic ∧
    f.kp * f.km * (f.gp * f.gm + f.c) = sf.kp * sf.km * (sf.gp * sf.gm + sf.c) ∧
    (1 + sf.p ^ 2 / 3) / 12 *
      (6 * (sf.Qtt + 2 * θ * (sf.T0 / 6) + θ ^ 2 * sf.Qss) -
       ρ / 2 * (sf.Ap * sf.edgeE 1 θ + sf.Am * sf.edgeE (-1) θ)) =
      f.J_rho ρ (eps * θ) := by
  intro f eps
  have hq_eq : f.q = |sf.q| := toFaceVars_q sf hpq
  have hp_eq : f.p = |sf.p| := rfl
  have hB_eq : f.B = sf.B := rfl
  have h_a : f.a = sf.a := by
    unfold FaceVars.a SignedFaceVars.a a_q; rw [hp_eq, hq_eq, sq_abs, sq_abs]
  have h_A : f.A = sf.A := by
    unfold FaceVars.A SignedFaceVars.A A_q
    have : a_q f.p f.q = a_q sf.p sf.q := h_a
    rw [this]
  have heps2 : eps ^ 2 = 1 := by
    dsimp only [eps]; rw [mul_pow, signOf_sq, signOf_sq]; norm_num
  have h_det : f.u * f.w - f.v ^ 2 = sf.u * sf.w - sf.v ^ 2 := by
    change sf.u * sf.w - (eps * sf.v) ^ 2 = sf.u * sf.w - sf.v ^ 2
    rw [mul_pow, heps2, one_mul]
  obtain ⟨hX, hZ2, hIc, hBprod, _⟩ := toFaceVars_cap_eq sf hpq
  obtain ⟨hQtt, hQss, hT0, hJ⟩ := toFaceVars_quad_eq sf hpq ρ θ
  have hI1 : f.I1 = sf.I1 := by unfold FaceVars.I1 SignedFaceVars.I1; rw [hX, h_a, hB_eq]
  have hI2 : f.I2 = sf.I2 := by unfold FaceVars.I2 SignedFaceVars.I2; rw [hX, h_a, h_A, hB_eq]
  have hI3ub : f.I3ub = sf.I3ub := by
    unfold FaceVars.I3ub SignedFaceVars.I3ub
    rw [hZ2, hX, h_a, hB_eq, hp_eq, hq_eq, sq_abs, sq_abs]
  exact ⟨h_a, h_A, h_det, hQtt, hQss, hT0, hX, hZ2, hI1, hI2, hI3ub, hIc, hBprod, hJ⟩

/-- Cap middle-third upper bounds transfer cleanly across sign normalization. -/
theorem toFaceVars_cap_bounds (sf : SignedFaceVars) (hpq : |sf.p| + |sf.q| < 1)
    (hkp3 : sf.kp * (1 + |sf.q| / (1 + sf.p)) ≤ 3 * (1 - sf.B))
    (hkm3 : sf.km * (1 + |sf.q| / (1 - sf.p)) ≤ 3 * (1 - sf.B)) :
    sf.toFaceVars.kp * (1 + sf.toFaceVars.g) ≤ 3 * (1 - sf.toFaceVars.B) ∧
    sf.toFaceVars.km * (1 + sf.toFaceVars.r) ≤ 3 * (1 - sf.toFaceVars.B) := by
  let f := sf.toFaceVars
  have hg_eq : f.g = |sf.q| / (1 + |sf.p|) := toFaceVars_g sf hpq
  have hr_eq : f.r = |sf.q| / (1 - |sf.p|) := rfl
  have hB_eq : f.B = sf.B := rfl
  obtain ⟨_, _, _, _, hcase⟩ := toFaceVars_cap_eq sf hpq
  rcases hcase with ⟨hp, hkp, hkm⟩ | ⟨hp, hkp, hkm⟩
  · rw [hkp, hkm, hg_eq, hr_eq, abs_of_nonneg hp, hB_eq]
    exact ⟨hkp3, hkm3⟩
  · rw [hkp, hkm, hg_eq, hr_eq, abs_of_neg hp, hB_eq]
    have h1 : 1 + -sf.p = 1 - sf.p := by ring
    have h2 : 1 - -sf.p = 1 + sf.p := by ring
    rw [h1, h2]
    exact ⟨hkm3, hkp3⟩

end SignedFaceVars

/-! ### Part 4: Exact Cyclic Second-Variation Decoupling (`n = 6` and all `n ≥ 7`) -/

/-- Exact cyclic successor index on `Fin n`. -/
def nextFin {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

theorem nextFin_bijective {n : ℕ} (hn : 0 < n) : Function.Bijective (nextFin hn) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro a b h
  have hmod : (a.val + 1) % n = (b.val + 1) % n := congrArg Fin.val h
  apply Fin.ext
  by_cases ha : a.val + 1 < n <;> by_cases hb : b.val + 1 < n
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod; omega
  · have hb1 : b.val + 1 = n := by omega
    rw [Nat.mod_eq_of_lt ha, hb1, Nat.mod_self] at hmod; omega
  · have ha1 : a.val + 1 = n := by omega
    rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt hb] at hmod; omega
  · omega

/-- Exact side-face second-variation quadratic form `Q_side(α, β)` of a unit-tangent stationary
convex `n`-gonal prism under cap-fixed side-face tilting `ψ_i = α_i η_i + β_i ξ_i`. -/
def prismQSide {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (sf : Fin n → SignedFaceVars)
    (α β : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n,
    (F i / 2) * (α i ^ 2 * (sf i).Qtt + 2 * α i * β i * ((sf i).T0 / 6) + β i ^ 2 * (sf i).Qss)) +
  (∑ i : Fin n,
    let j := nextFin hn i
    let Bi := α i * (1 + (sf i).q) + β i * (sf i).p
    let Ai := α i * (-(sf i).p / 3) + β i * (1 - (sf i).q / 3)
    let Bj := α j * (1 - (sf j).q) - β j * (sf j).p
    let Aj := α j * (-(sf j).p / 3) + β j * (-1 - (sf j).q / 3)
    (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3))

/-- Single-edge decoupling step for any two adjacent signed side faces meeting at `s_i = +1`, `s_j = -1`. -/
theorem adjacent_edge_decouple (sfi sfj : SignedFaceVars)
    (hpqi : |sfi.p| + |sfi.q| < 1) (hpqj : |sfj.p| + |sfj.q| < 1)
    (θi θj : ℝ) :
    let si := s0 sfi.p
    let sj := s0 sfj.p
    let Bi := si * (1 + (sfi.q + sfi.p * θi))
    let Ai := si * (-sfi.p / 3 + (1 - sfi.q / 3) * θi)
    let Bj := sj * (1 - (sfj.q + sfj.p * θj))
    let Aj := sj * (-sfj.p / 3 + (-1 - sfj.q / 3) * θj)
    (1 + sfi.p ^ 2 / 3) * sfi.edgeE 1 θi + (1 + sfj.p ^ 2 / 3) * sfj.edgeE (-1) θj ≤
      6 * (Ai * Aj + Bi * Bj / 3) := by
  intro si sj Bi Ai Bj Aj
  let Yi := si * (sfi.p + (sfi.q - 3 * 1) * θi)
  let Yj := sj * (sfj.p + (sfj.q - 3 * (-1)) * θj)
  let ui := si * (|sfi.q| + (|sfi.p| + |sfi.q - 3 * 1| / 5) * |θi|)
  let uj := sj * (|sfj.q| + (|sfj.p| + |sfj.q - 3 * (-1)| / 5) * |θj|)
  have hsi : 0 < si := s0_pos sfi.p
  have hsj : 0 < sj := s0_pos sfj.p
  have hui : 0 ≤ ui := by
    dsimp only [ui]
    exact mul_nonneg (le_of_lt hsi) (by positivity)
  have huj : 0 ≤ uj := by
    dsimp only [uj]
    exact mul_nonneg (le_of_lt hsj) (by positivity)
  have hpi1 : -1 ≤ sfi.p ∧ sfi.p ≤ 1 := by
    have := abs_lt.mp (show |sfi.p| < 1 by linarith [abs_nonneg sfi.q])
    exact ⟨le_of_lt this.1, le_of_lt this.2⟩
  have hpj1 : -1 ≤ sfj.p ∧ sfj.p ≤ 1 := by
    have := abs_lt.mp (show |sfj.p| < 1 by linarith [abs_nonneg sfj.q])
    exact ⟨le_of_lt this.1, le_of_lt this.2⟩
  have hs0_diff : 5 * |si - sj| ≤ |sfi.p * si + sfj.p * sj| :=
    s0_diff_bound hpi1.1 hpi1.2 hpj1.1 hpj1.2
  have hsum_split : sfi.p * si + sfj.p * sj =
      (Yi + Yj) - si * (sfi.q - 3 * 1) * θi - sj * (sfj.q - 3 * (-1)) * θj := by
    dsimp only [Yi, Yj]; ring
  have htri1 : |sfi.p * si + sfj.p * sj| ≤
      |Yi + Yj| + si * |sfi.q - 3 * 1| * |θi| + sj * |sfj.q - 3 * (-1)| * |θj| := by
    rw [hsum_split]
    have h1 := abs_sub (Yi + Yj - si * (sfi.q - 3 * 1) * θi) (sj * (sfj.q - 3 * (-1)) * θj)
    have h2 := abs_sub (Yi + Yj) (si * (sfi.q - 3 * 1) * θi)
    have h3 : |si * (sfi.q - 3 * 1) * θi| = si * |sfi.q - 3 * 1| * |θi| := by
      rw [abs_mul, abs_mul, abs_of_pos hsi]
    have h4 : |sj * (sfj.q - 3 * (-1)) * θj| = sj * |sfj.q - 3 * (-1)| * |θj| := by
      rw [abs_mul, abs_mul, abs_of_pos hsj]
    linarith
  have hBdiff_eq : Bi - Bj = (si - sj) + si * (sfi.q + sfi.p * θi) + sj * (sfj.q + sfj.p * θj) := by
    dsimp only [Bi, Bj]; ring
  have hBdiff : |Bi - Bj| ≤ |Yi + Yj| / 5 + ui + uj := by
    have h3 : |si * (sfi.q + sfi.p * θi)| ≤ si * (|sfi.q| + |sfi.p| * |θi|) := by
      rw [abs_mul, abs_of_pos hsi]
      have := abs_add_le sfi.q (sfi.p * θi)
      rw [abs_mul] at this
      exact mul_le_mul_of_nonneg_left this (le_of_lt hsi)
    have h4 : |sj * (sfj.q + sfj.p * θj)| ≤ sj * (|sfj.q| + |sfj.p| * |θj|) := by
      rw [abs_mul, abs_of_pos hsj]
      have := abs_add_le sfj.q (sfj.p * θj)
      rw [abs_mul] at this
      exact mul_le_mul_of_nonneg_left this (le_of_lt hsj)
    have hs_le : |si - sj| ≤ (|Yi + Yj| + si * |sfi.q - 3 * 1| * |θi| + sj * |sfj.q - 3 * (-1)| * |θj|) / 5 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
      dsimp only [si, sj] at hs0_diff htri1 ⊢
      linarith only [hs0_diff, htri1]
    calc |Bi - Bj|
        = |(si - sj) + si * (sfi.q + sfi.p * θi) + sj * (sfj.q + sfj.p * θj)| := by rw [hBdiff_eq]
      _ ≤ |(si - sj) + si * (sfi.q + sfi.p * θi)| + |sj * (sfj.q + sfj.p * θj)| := abs_add_le _ _
      _ ≤ |si - sj| + |si * (sfi.q + sfi.p * θi)| + |sj * (sfj.q + sfj.p * θj)| := by
          linarith only [abs_add_le (si - sj) (si * (sfi.q + sfi.p * θi))]
      _ ≤ (|Yi + Yj| + si * |sfi.q - 3 * 1| * |θi| + sj * |sfj.q - 3 * (-1)| * |θj|) / 5 +
          si * (|sfi.q| + |sfi.p| * |θi|) + sj * (|sfj.q| + |sfj.p| * |θj|) := by
          linarith only [hs_le, h3, h4]
      _ = |Yi + Yj| / 5 + ui + uj := by dsimp only [ui, uj]; ring
  have hdec := edge_product_decouple hBdiff hui huj
  have hLHS : (Bi ^ 2 - Yi ^ 2 / 3 - 25 * ui ^ 2 / 11) + (Bj ^ 2 - Yj ^ 2 / 3 - 25 * uj ^ 2 / 11) =
      (1 + sfi.p ^ 2 / 3) * sfi.edgeE 1 θi + (1 + sfj.p ^ 2 / 3) * sfj.edgeE (-1) θj := by
    unfold SignedFaceVars.edgeE
    dsimp only [Bi, Bj, Yi, Yj, ui, uj]
    have hsi2 : si ^ 2 = 1 + sfi.p ^ 2 / 3 := s0_sq sfi.p
    have hsj2 : sj ^ 2 = 1 + sfj.p ^ 2 / 3 := s0_sq sfj.p
    rw [← hsi2, ← hsj2]
    ring
  have hRHS : 2 * Bi * Bj + 2 * Yi * Yj / 3 = 6 * (Ai * Aj + Bi * Bj / 3) := by
    dsimp only [Ai, Aj, Yi, Yj]; ring
  linarith

/-- Master decoupling lemma: given ANY diagonal-1, edge-correlation-`(-ρ)` (`ρ ≥ 0`) nonnegative
convex combination of `prismQSide` tests, we obtain `0 ≤ ∑ F_i * (toFaceVars (sf i)).J_rho ρ (θ' i)`! -/
theorem cyclic_decouple_from_corr {n : ℕ} (hn : 0 < n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (F : Fin n → ℝ) (sf : Fin n → SignedFaceVars)
    (hFpos : ∀ i, 0 < F i)
    (hpq : ∀ i, |(sf i).p| + |(sf i).q| < 1)
    (hAp_nn : ∀ i, 0 ≤ (sf i).Ap)
    (hmatch : ∀ i, F i * (sf i).Ap = F (nextFin hn i) * (sf (nextFin hn i)).Am)
    (θ : Fin n → ℝ)
    (hcorr : 0 ≤
      (∑ i : Fin n,
        (F i / 2) * (1 + (sf i).p ^ 2 / 3) *
          ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss)) +
      (-ρ) * (∑ i : Fin n,
        let j := nextFin hn i
        let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
        let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
        let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
        let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
        (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3))) :
    0 ≤ ∑ i : Fin n,
      F i * (sf i).toFaceVars.J_rho ρ (signOf (sf i).p * signOf (sf i).q * θ i) := by
  have hedge :
      (-ρ) * (∑ i : Fin n,
        let j := nextFin hn i
        let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
        let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
        let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
        let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
        (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) ≤
      ∑ i : Fin n,
        (-ρ / 24) * (F i * (1 + (sf i).p ^ 2 / 3) *
          ((sf i).Ap * (sf i).edgeE 1 (θ i) + (sf i).Am * (sf i).edgeE (-1) (θ i))) := by
    have hsum_le :
        ∑ i : Fin n,
          (F i * (sf i).Ap / 24) *
            ((1 + (sf i).p ^ 2 / 3) * (sf i).edgeE 1 (θ i) +
             (1 + (sf (nextFin hn i)).p ^ 2 / 3) * (sf (nextFin hn i)).edgeE (-1) (θ (nextFin hn i))) ≤
        ∑ i : Fin n,
          let j := nextFin hn i
          let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
          let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
          let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
          let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
          (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hdec := adjacent_edge_decouple (sf i) (sf (nextFin hn i)) (hpq i) (hpq (nextFin hn i))
        (θ i) (θ (nextFin hn i))
      have hw : 0 ≤ F i * (sf i).Ap / 24 := by
        have := hFpos i; have := hAp_nn i; positivity
      have hmul := mul_le_mul_of_nonneg_left hdec hw
      linarith
    have hmul_neg :
        (-ρ) * (∑ i : Fin n,
          let j := nextFin hn i
          let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
          let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
          let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
          let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
          (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) ≤
        (-ρ) * (∑ i : Fin n,
          (F i * (sf i).Ap / 24) *
            ((1 + (sf i).p ^ 2 / 3) * (sf i).edgeE 1 (θ i) +
             (1 + (sf (nextFin hn i)).p ^ 2 / 3) * (sf (nextFin hn i)).edgeE (-1) (θ (nextFin hn i)))) :=
      mul_le_mul_of_nonpos_left hsum_le (by linarith)
    have hreindex :
        ∑ i : Fin n,
          (F (nextFin hn i) * (sf (nextFin hn i)).Am / 24) *
            ((1 + (sf (nextFin hn i)).p ^ 2 / 3) * (sf (nextFin hn i)).edgeE (-1) (θ (nextFin hn i))) =
        ∑ i : Fin n,
          (F i * (sf i).Am / 24) * ((1 + (sf i).p ^ 2 / 3) * (sf i).edgeE (-1) (θ i)) :=
      Fintype.sum_bijective (nextFin hn) (nextFin_bijective hn) _ _ (fun _ => rfl)
    have hsplit :
        (-ρ) * (∑ i : Fin n,
          (F i * (sf i).Ap / 24) *
            ((1 + (sf i).p ^ 2 / 3) * (sf i).edgeE 1 (θ i) +
             (1 + (sf (nextFin hn i)).p ^ 2 / 3) * (sf (nextFin hn i)).edgeE (-1) (θ (nextFin hn i)))) =
        ∑ i : Fin n,
          (-ρ / 24) * (F i * (1 + (sf i).p ^ 2 / 3) *
            ((sf i).Ap * (sf i).edgeE 1 (θ i) + (sf i).Am * (sf i).edgeE (-1) (θ i))) := by
      have hterm : ∀ i : Fin n,
          (F i * (sf i).Ap / 24) *
            ((1 + (sf i).p ^ 2 / 3) * (sf i).edgeE 1 (θ i) +
             (1 + (sf (nextFin hn i)).p ^ 2 / 3) * (sf (nextFin hn i)).edgeE (-1) (θ (nextFin hn i))) =
          (F i * (sf i).Ap / 24) * ((1 + (sf i).p ^ 2 / 3) * (sf i).edgeE 1 (θ i)) +
          (F (nextFin hn i) * (sf (nextFin hn i)).Am / 24) *
            ((1 + (sf (nextFin hn i)).p ^ 2 / 3) * (sf (nextFin hn i)).edgeE (-1) (θ (nextFin hn i))) := by
        intro i; rw [← hmatch i]; ring
      simp_rw [hterm, Finset.sum_add_distrib, hreindex, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have htot :
      ∑ i : Fin n,
        F i * (sf i).toFaceVars.J_rho ρ (signOf (sf i).p * signOf (sf i).q * θ i) =
      (∑ i : Fin n,
        (F i / 2) * (1 + (sf i).p ^ 2 / 3) *
          ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss)) +
      (∑ i : Fin n,
        (-ρ / 24) * (F i * (1 + (sf i).p ^ 2 / 3) *
          ((sf i).Ap * (sf i).edgeE 1 (θ i) + (sf i).Am * (sf i).edgeE (-1) (θ i)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinv := (SignedFaceVars.toFaceVars_invariance (sf i) (hpq i) ρ (θ i)).2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [← hinv]; ring
  linarith

/-- Evaluating `prismQSide` on a scalar-modulated profile `α_i = c_i s0(p_i)`, `β_i = c_i s0(p_i) θ_i`. -/
theorem prismQSide_scaled {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (sf : Fin n → SignedFaceVars)
    (c θ : Fin n → ℝ) :
    prismQSide hn F sf (fun i => c i * s0 (sf i).p) (fun i => c i * s0 (sf i).p * θ i) =
      (∑ i : Fin n,
        c i ^ 2 * ((F i / 2) * (1 + (sf i).p ^ 2 / 3) *
          ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss))) +
      (∑ i : Fin n,
        (c i * c (nextFin hn i)) *
          (let j := nextFin hn i
           let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
           let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
           let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
           let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
           (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3))) := by
  unfold prismQSide
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : (s0 (sf i).p) ^ 2 = 1 + (sf i).p ^ 2 / 3 := s0_sq (sf i).p
    rw [← hsq]; ring
  · refine Finset.sum_congr rfl fun i _ => by ring

/-- Single-face diagonal test: summing `prismQSide` over `k : Fin n` with `c_i = δ_{i, k}` kills all
edge couplings and preserves unit weight on every face `i` (requiring `n ≥ 2`). -/
theorem prismQSide_diag_avg {n : ℕ} (hn2 : 2 ≤ n) (F : Fin n → ℝ) (sf : Fin n → SignedFaceVars)
    (hQ : ∀ α β, 0 ≤ prismQSide (by omega : 0 < n) F sf α β) (θ : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n,
      (F i / 2) * (1 + (sf i).p ^ 2 / 3) *
        ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss) := by
  have hn : 0 < n := by omega
  let c : Fin n → Fin n → ℝ := fun k i => if i = k then 1 else 0
  have hsum_nn : 0 ≤ ∑ k : Fin n,
      prismQSide hn F sf (fun i => c k i * s0 (sf i).p) (fun i => c k i * s0 (sf i).p * θ i) :=
    Finset.sum_nonneg fun k _ => hQ _ _
  have hrew : ∀ k : Fin n,
      prismQSide hn F sf (fun i => c k i * s0 (sf i).p) (fun i => c k i * s0 (sf i).p * θ i) =
      (F k / 2) * (1 + (sf k).p ^ 2 / 3) *
        ((sf k).Qtt + 2 * θ k * ((sf k).T0 / 6) + θ k ^ 2 * (sf k).Qss) := by
    intro k
    rw [prismQSide_scaled]
    have hdiag : ∑ i : Fin n,
        c k i ^ 2 * ((F i / 2) * (1 + (sf i).p ^ 2 / 3) *
          ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss)) =
        (F k / 2) * (1 + (sf k).p ^ 2 / 3) *
          ((sf k).Qtt + 2 * θ k * ((sf k).T0 / 6) + θ k ^ 2 * (sf k).Qss) := by
      rw [Finset.sum_eq_single k]
      · simp [c]
      · intro i _ hik; simp [c, hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hedge0 : ∑ i : Fin n,
        (c k i * c k (nextFin hn i)) *
          (let j := nextFin hn i
           let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
           let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
           let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
           let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
           (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : nextFin hn i ≠ i := by
        intro heq
        have hval : (i.val + 1) % n = i.val := congrArg Fin.val heq
        by_cases hi : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hi] at hval; omega
        · have hi1 : i.val + 1 = n := by omega
          rw [hi1, Nat.mod_self] at hval; omega
      by_cases hik : i = k
      · subst hik
        have : nextFin hn i ≠ i := hne
        simp [c, this]
      · simp [c, hik]
    rw [hdiag, hedge0, add_zero]
  simp_rw [hrew] at hsum_nn
  exact hsum_nn

/-- Cyclic second-variation decoupling for `n = 6` (and any even `n ≥ 6`), `ρ = 1`, arbitrary
normalized per-face shear `θ' : Fin n → ℝ`! -/
theorem cyclic_second_variation_nonneg_even {n : ℕ} (hn6 : 6 ≤ n) (heven : n % 2 = 0)
    (F : Fin n → ℝ) (sf : Fin n → SignedFaceVars)
    (hFpos : ∀ i, 0 < F i)
    (hpq : ∀ i, |(sf i).p| + |(sf i).q| < 1)
    (hAp_nn : ∀ i, 0 ≤ (sf i).Ap)
    (hmatch : ∀ i, F i * (sf i).Ap = F (nextFin (by omega : 0 < n) i) * (sf (nextFin (by omega : 0 < n) i)).Am)
    (hQ : ∀ α β, 0 ≤ prismQSide (by omega : 0 < n) F sf α β)
    (θ' : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, F i * (sf i).toFaceVars.J_rho 1 (θ' i) := by
  have hn : 0 < n := by omega
  let θ : Fin n → ℝ := fun i => signOf (sf i).p * signOf (sf i).q * θ' i
  have hθ_back : ∀ i, signOf (sf i).p * signOf (sf i).q * θ i = θ' i := by
    intro i; dsimp only [θ]
    have h1 : (signOf (sf i).p * signOf (sf i).q) ^ 2 = 1 := by
      rw [mul_pow, signOf_sq, signOf_sq]; norm_num
    calc signOf (sf i).p * signOf (sf i).q * (signOf (sf i).p * signOf (sf i).q * θ' i)
        = (signOf (sf i).p * signOf (sf i).q) ^ 2 * θ' i := by ring
      _ = θ' i := by rw [h1, one_mul]
  have htest := hQ (fun i => altSign i.val * s0 (sf i).p) (fun i => altSign i.val * s0 (sf i).p * θ i)
  rw [prismQSide_scaled] at htest
  have hcorr : 0 ≤
      (∑ i : Fin n,
        (F i / 2) * (1 + (sf i).p ^ 2 / 3) *
          ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss)) +
      (-1) * (∑ i : Fin n,
        let j := nextFin hn i
        let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
        let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
        let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
        let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
        (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) := by
    have h1 : ∀ i : Fin n, altSign i.val ^ 2 = 1 := fun i => altSign_sq i.val
    have h2 : ∀ i : Fin n, altSign i.val * altSign (nextFin hn i).val = -1 := fun i =>
      altSign_adj_mul heven i
    simp_rw [h1, one_mul, h2] at htest
    have heq : (-1 : ℝ) * (∑ i : Fin n,
        let j := nextFin hn i
        let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
        let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
        let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
        let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
        (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) =
        ∑ i : Fin n, (-1 : ℝ) *
        (let j := nextFin hn i
         let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
         let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
         let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
         let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
         (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) := Finset.mul_sum _ _ _
    rw [heq]
    exact htest
  have hres := cyclic_decouple_from_corr hn 1 (by norm_num) F sf hFpos hpq hAp_nn hmatch θ hcorr
  simpa only [hθ_back] using hres

/-- Cyclic second-variation decoupling for ALL `n ≥ 7` (both even AND odd!), `ρ = 7/8`, arbitrary
normalized per-face shear `θ' : Fin n → ℝ`! -/
theorem cyclic_second_variation_nonneg_n7 {n : ℕ} (hn7 : 7 ≤ n)
    (F : Fin n → ℝ) (sf : Fin n → SignedFaceVars)
    (hFpos : ∀ i, 0 < F i)
    (hpq : ∀ i, |(sf i).p| + |(sf i).q| < 1)
    (hAp_nn : ∀ i, 0 ≤ (sf i).Ap)
    (hmatch : ∀ i, F i * (sf i).Ap = F (nextFin (by omega : 0 < n) i) * (sf (nextFin (by omega : 0 < n) i)).Am)
    (hQ : ∀ α β, 0 ≤ prismQSide (by omega : 0 < n) F sf α β)
    (θ' : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, F i * (sf i).toFaceVars.J_rho (7 / 8) (θ' i) := by
  have hn : 0 < n := by omega
  let θ : Fin n → ℝ := fun i => signOf (sf i).p * signOf (sf i).q * θ' i
  have hθ_back : ∀ i, signOf (sf i).p * signOf (sf i).q * θ i = θ' i := by
    intro i; dsimp only [θ]
    have h1 : (signOf (sf i).p * signOf (sf i).q) ^ 2 = 1 := by
      rw [mul_pow, signOf_sq, signOf_sq]; norm_num
    calc signOf (sf i).p * signOf (sf i).q * (signOf (sf i).p * signOf (sf i).q * θ' i)
        = (signOf (sf i).p * signOf (sf i).q) ^ 2 * θ' i := by ring
      _ = θ' i := by rw [h1, one_mul]
  let Dsum := ∑ i : Fin n,
    (F i / 2) * (1 + (sf i).p ^ 2 / 3) *
      ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss)
  let Esum := ∑ i : Fin n,
    let j := nextFin hn i
    let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
    let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
    let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
    let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
    (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)
  have hD_nn : 0 ≤ Dsum := prismQSide_diag_avg (by omega) F sf hQ θ
  have hcorr : 0 ≤ Dsum + (-(7 / 8 : ℝ)) * Esum := by
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · have htest := hQ (fun i => altSign i.val * s0 (sf i).p) (fun i => altSign i.val * s0 (sf i).p * θ i)
      rw [prismQSide_scaled] at htest
      have h1 : ∀ i : Fin n, altSign i.val ^ 2 = 1 := fun i => altSign_sq i.val
      have h2 : ∀ i : Fin n, altSign i.val * altSign (nextFin hn i).val = -1 := fun i =>
        altSign_adj_mul heven i
      simp_rw [h1, one_mul, h2] at htest
      have hDE : 0 ≤ Dsum - Esum := by
        have hEq : ∑ i : Fin n, (-1 : ℝ) *
            (let j := nextFin hn i
             let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
             let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
             let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
             let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
             (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) = -Esum := by
          rw [← Finset.mul_sum]; ring
        have htest' : 0 ≤ Dsum + (-Esum) := by rwa [hEq] at htest
        linarith
      linarith
    · -- Odd `n ≥ 7`: average the 2-component `signedOddVec` test over all `n` cyclic shifts!
      let cDot : Fin n → ℝ := fun j =>
        (signedOddVec j.val).1 * (signedOddVec ((j.val + 1) % n)).1 +
        (signedOddVec j.val).2 * (signedOddVec ((j.val + 1) % n)).2
      have hcDot_le : ∀ j : Fin n, cDot j ≤ -(7 / 8 : ℝ) := fun j => by
        linarith [signedOddVec_adj_dot_le hn7 hodd j]
      obtain ⟨_, t, ht0, ht1, ht_eq⟩ := exact_cyclic_correlation_weights hn (7 / 8) (by norm_num) cDot hcDot_le
      have hshift_bij : ∀ i : Fin n, Function.Bijective (fun k : Fin n => (⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
        intro i
        refine (Finite.injective_iff_bijective).mp ?_
        intro a b hab
        have hmod : (i.val + a.val) % n = (i.val + b.val) % n := congrArg Fin.val hab
        apply Fin.ext
        by_cases ha : i.val + a.val < n <;> by_cases hb : i.val + b.val < n
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod; omega
        · have hb' : i.val + b.val - n < n := by omega
          rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hb'] at hmod; omega
        · have ha' : i.val + a.val - n < n := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb] at hmod; omega
        · have ha' : i.val + a.val - n < n := by omega
          have hb' : i.val + b.val - n < n := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt ha',
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hb'] at hmod; omega
      let u1 : Fin n → Fin n → ℝ := fun k i => (signedOddVec ((i.val + k.val) % n)).1
      let u2 : Fin n → Fin n → ℝ := fun k i => (signedOddVec ((i.val + k.val) % n)).2
      have hsum_nn : 0 ≤ ∑ k : Fin n,
          (prismQSide hn F sf (fun i => u1 k i * s0 (sf i).p) (fun i => u1 k i * s0 (sf i).p * θ i) +
           prismQSide hn F sf (fun i => u2 k i * s0 (sf i).p) (fun i => u2 k i * s0 (sf i).p * θ i)) :=
        Finset.sum_nonneg fun k _ => add_nonneg (hQ _ _) (hQ _ _)
      have hsum_eval :
          ∑ k : Fin n,
            (prismQSide hn F sf (fun i => u1 k i * s0 (sf i).p) (fun i => u1 k i * s0 (sf i).p * θ i) +
             prismQSide hn F sf (fun i => u2 k i * s0 (sf i).p) (fun i => u2 k i * s0 (sf i).p * θ i)) =
          (n : ℝ) * (Dsum + ((∑ j : Fin n, cDot j) / (n : ℝ)) * Esum) := by
        simp_rw [prismQSide_scaled]
        have hre : ∀ k : Fin n,
            ((∑ i : Fin n, u1 k i ^ 2 * ((F i / 2) * (1 + (sf i).p ^ 2 / 3) *
                ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss))) +
             (∑ i : Fin n, (u1 k i * u1 k (nextFin hn i)) *
                (let j := nextFin hn i
                 let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
                 let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
                 let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
                 let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
                 (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)))) +
            ((∑ i : Fin n, u2 k i ^ 2 * ((F i / 2) * (1 + (sf i).p ^ 2 / 3) *
                ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss))) +
             (∑ i : Fin n, (u2 k i * u2 k (nextFin hn i)) *
                (let j := nextFin hn i
                 let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
                 let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
                 let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
                 let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
                 (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)))) =
            Dsum +
            ∑ i : Fin n, cDot ⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩ *
                (let j := nextFin hn i
                 let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
                 let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
                 let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
                 let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
                 (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) := by
          intro k
          have hDpart :
              (∑ i : Fin n, u1 k i ^ 2 * ((F i / 2) * (1 + (sf i).p ^ 2 / 3) *
                  ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss))) +
              (∑ i : Fin n, u2 k i ^ 2 * ((F i / 2) * (1 + (sf i).p ^ 2 / 3) *
                  ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss))) = Dsum := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hnorm := signedOddVec_norm_sq ((i.val + k.val) % n)
            let term := (F i / 2) * (1 + (sf i).p ^ 2 / 3) *
              ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss)
            change u1 k i ^ 2 * term + u2 k i ^ 2 * term = term
            dsimp only [u1, u2]
            calc (signedOddVec ((i.val + k.val) % n)).1 ^ 2 * term +
                 (signedOddVec ((i.val + k.val) % n)).2 ^ 2 * term
                = ((signedOddVec ((i.val + k.val) % n)).1 ^ 2 +
                   (signedOddVec ((i.val + k.val) % n)).2 ^ 2) * term := by ring
              _ = 1 * term := by rw [hnorm]
              _ = term := one_mul term
          have hEpart :
              (∑ i : Fin n, (u1 k i * u1 k (nextFin hn i)) *
                  (let j := nextFin hn i
                   let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
                   let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
                   let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
                   let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
                   (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3))) +
              (∑ i : Fin n, (u2 k i * u2 k (nextFin hn i)) *
                  (let j := nextFin hn i
                   let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
                   let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
                   let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
                   let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
                   (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3))) =
              ∑ i : Fin n, cDot ⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩ *
                  (let j := nextFin hn i
                   let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
                   let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
                   let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
                   let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
                   (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hmod_next : ((nextFin hn i).val + k.val) % n = ((i.val + k.val) % n + 1) % n := by
              unfold nextFin; dsimp only
              rw [Nat.add_mod ((i.val + 1) % n) k.val, Nat.mod_mod, ← Nat.add_mod,
                  Nat.add_mod ((i.val + k.val) % n) 1, Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            dsimp only [u1, u2, cDot]
            rw [hmod_next]; ring
          linarith
        simp_rw [hre, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ i : Fin n,
            ∑ k : Fin n, cDot ⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩ *
              (let j := nextFin hn i
               let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
               let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
               let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
               let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
               (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) =
            (∑ j : Fin n, cDot j) *
              (let j := nextFin hn i
               let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
               let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
               let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
               let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
               (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) := by
          intro i
          rw [← Finset.sum_mul]
          congr 1
          exact Fintype.sum_bijective (fun k : Fin n => (⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩ : Fin n))
            (hshift_bij i) _ _ (fun _ => rfl)
        simp_rw [hinner, ← Finset.mul_sum]
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        dsimp only [Esum]
        field_simp [hn_ne]
      rw [hsum_eval] at hsum_nn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hring_nn : 0 ≤ Dsum + ((∑ j : Fin n, cDot j) / (n : ℝ)) * Esum :=
        nonneg_of_mul_nonneg_right hsum_nn hn_pos
      have hmix : 0 ≤ t * (Dsum + ((∑ j : Fin n, cDot j) / (n : ℝ)) * Esum) + (1 - t) * Dsum :=
        add_nonneg (mul_nonneg ht0 hring_nn) (mul_nonneg (by linarith) hD_nn)
      have hcomb : t * (Dsum + ((∑ j : Fin n, cDot j) / (n : ℝ)) * Esum) + (1 - t) * Dsum =
          Dsum + (-(7 / 8 : ℝ)) * Esum := by
        calc t * (Dsum + ((∑ j : Fin n, cDot j) / (n : ℝ)) * Esum) + (1 - t) * Dsum
            = Dsum + (t * ((∑ j : Fin n, cDot j) / (n : ℝ))) * Esum := by ring
          _ = Dsum + (-(7 / 8 : ℝ)) * Esum := by rw [ht_eq]
      linarith
  have hres := cyclic_decouple_from_corr hn (7 / 8) (by norm_num) F sf hFpos hpq hAp_nn hmatch θ hcorr
  simpa only [hθ_back] using hres

/-! ### Part 5: 3D Unit-Tangent Stationary Convex `n`-Gonal Prism (`StationaryUnitPrism`) -/

/-- A stationary convex `n`-gonal prism (`n ≥ 6`) circumscribed about the unit sphere `B³`
(with NO parallelism assumption: arbitrary skew cap half-tilt `b ∈ [0, 1)` and cap normals
`N_+ = (b, 0, c_cap)`, `N_- = (b, 0, -c_cap)` where `b² + c_cap² = 1`).
Every field is a primitive 3D geometric condition of a unit-tangent stationary convex prism;
all feasibility inequalities (`B ≤ 4/9`, `H² ≥ 16/27`, `H ≥ 5a/7`, `hunit`, `hB_eq`, `hkp3`, `hkm3`,
`hQtt`, `hQss`, `hPR`) and all four global moment identities are PROVED below as theorems! -/
structure StationaryUnitPrism (n : ℕ) where
  hn6 : 6 ≤ n
  V : ℝ
  hVpos : 0 < V
  -- Cap frame: `N_+ = (b, 0, c_cap)`, `N_- = (b, 0, -c_cap)` (`b = 0` is parallel, `b > 0` is skew!)
  b : ℝ
  c_cap : ℝ
  hb0 : 0 ≤ b
  hc_pos : 0 < c_cap
  hbc : b ^ 2 + c_cap ^ 2 = 1
  -- Cap areas (positive)
  Fp : ℝ
  Fm : ℝ
  hFp_pos : 0 < Fp
  hFm_pos : 0 < Fm
  -- Unit ball containment `-e₁ ∈ B³ ⊂ P` + middle-third cap centroid bound on the minimizing cap
  hcap_mid : b = 0 ∨ 3 * b - 2 / b ≤ -1
  -- Side faces `i : Fin n`: unit normals, positive areas, bilinear coordinates, dual tangent frames
  N : Fin n → Vec3
  hN_unit : ∀ i, dot3 (N i) (N i) = 1
  F : Fin n → ℝ
  hF_pos : ∀ i, 0 < F i
  p : Fin n → ℝ
  q : Fin n → ℝ
  hpq : ∀ i, |p i| + |q i| < 1
  -- Bilinear basis `(Us i, Vs i)` and dual basis `(es i, et i)` in `(N i)^⊥`, with `|Us i × Vs i| = F_i / 4`
  Us : Fin n → Vec3
  Vs : Fin n → Vec3
  es : Fin n → Vec3
  et : Fin n → Vec3
  hUsN : ∀ i, dot3 (Us i) (N i) = 0
  hVsN : ∀ i, dot3 (Vs i) (N i) = 0
  hesN : ∀ i, dot3 (es i) (N i) = 0
  hetN : ∀ i, dot3 (et i) (N i) = 0
  hesUs : ∀ i, dot3 (es i) (Us i) = 1
  hesVs : ∀ i, dot3 (es i) (Vs i) = 0
  hetUs : ∀ i, dot3 (et i) (Us i) = 0
  hetVs : ∀ i, dot3 (et i) (Vs i) = 1
  hF_area : ∀ i, dot3 (cross3 (Us i) (Vs i)) (cross3 (Us i) (Vs i)) = (F i / 4) ^ 2
  -- Tangential cap-plane decompositions `N_± = (1 - d_±) N_i + k_± l_±` on each side face `i`
  dp_g : Fin n → ℝ
  dm_g : Fin n → ℝ
  kp_g : Fin n → ℝ
  km_g : Fin n → ℝ
  hdp_pos : ∀ i, 0 < dp_g i
  hdm_pos : ∀ i, 0 < dm_g i
  hdp_eq : ∀ i, dp_g i = kp_g i * (1 - p i / 3 + q i ^ 2 / (3 * (1 + p i)))
  hdm_eq : ∀ i, dm_g i = km_g i * (1 + p i / 3 + q i ^ 2 / (3 * (1 - p i)))
  hNp_decomp : ∀ i,
    let lp : Vec3 :=
      ((et i).1 - (q i / (1 + p i)) * (es i).1,
       (et i).2.1 - (q i / (1 + p i)) * (es i).2.1,
       (et i).2.2 - (q i / (1 + p i)) * (es i).2.2)
    (b, 0, c_cap) =
      ((1 - dp_g i) * (N i).1 + kp_g i * lp.1,
       (1 - dp_g i) * (N i).2.1 + kp_g i * lp.2.1,
       (1 - dp_g i) * (N i).2.2 + kp_g i * lp.2.2)
  hNm_decomp : ∀ i,
    let lm : Vec3 :=
      (-(et i).1 - (q i / (1 - p i)) * (es i).1,
       -(et i).2.1 - (q i / (1 - p i)) * (es i).2.1,
       -(et i).2.2 - (q i / (1 - p i)) * (es i).2.2)
    (b, 0, -c_cap) =
      ((1 - dm_g i) * (N i).1 + km_g i * lm.1,
       (1 - dm_g i) * (N i).2.1 + km_g i * lm.2.1,
       (1 - dm_g i) * (N i).2.2 + km_g i * lm.2.2)
  -- Cap triangulation areas from cap centroid (tangency point `N_±`) to side-cap edges `t = ±1`
  hFp_tri : Fp = ∑ i : Fin n, F i * ap (p i) (q i) / 4
  hFm_tri : Fm = ∑ i : Fin n, F i * am (p i) (q i) / 4
  -- Concave cap-section centroid-triangle bound (`T_{+,i} ≤ Fp/3`, `T_{-,i} ≤ Fm/3`, proved in Part 1)
  hTp_le : ∀ i, F i * ap (p i) (q i) / 4 ≤ Fp / 3
  hTm_le : ∀ i, F i * am (p i) (q i) / 4 ≤ Fm / 3
  -- Cap centroid moment identities of the affine function `1 - b x_1` on caps `C_+` and `C_-`
  hcap_mom_p : ∑ i : Fin n, (F i * ap (p i) (q i) / 4) * (km_g i - (1 - b ^ 2)) = 0
  hcap_mom_m : ∑ i : Fin n, (F i * am (p i) (q i) / 4) * (kp_g i - (1 - b ^ 2)) = 0
  -- Middle-third upper bound on `1 - b x_1` at the cap vertices (`≤ 3(1 - b²)` from Part 1)
  hcap_vert_p : ∀ i, km_g i * (1 + |q i| / (1 - p i)) ≤ 3 * (1 - b ^ 2)
  hcap_vert_m : ∀ i, kp_g i * (1 + |q i| / (1 + p i)) ≤ 3 * (1 - b ^ 2)
  -- Unit-insphere surface-volume (`S = 3 V`), Minkowski closure (`∑ F_f N_f = 0`), and Lindelöf second moment
  hS_eq_3V : Fp + Fm + ∑ i : Fin n, F i = 3 * V
  hMink : ∀ v : Vec3,
    Fp * dot3 v (b, 0, c_cap) + Fm * dot3 v (b, 0, -c_cap) + ∑ i : Fin n, F i * dot3 v (N i) = 0
  hSecondMom : ∀ v : Vec3,
    Fp * (dot3 v (b, 0, c_cap)) ^ 2 + Fm * (dot3 v (b, 0, -c_cap)) ^ 2 +
      ∑ i : Fin n, F i * (dot3 v (N i)) ^ 2 = V * dot3 v v
  -- Shared lateral edge symmetry `F_i A_{i,+} = 4 L_e / sin ω_e = F_{i+1} A_{i+1,-}`
  hEdgeSym : ∀ i : Fin n,
    let j := nextFin (by omega : 0 < n) i
    let ui := dot3 (es i) (es i); let wi := dot3 (et i) (et i); let vi := dot3 (es i) (et i)
    let uj := dot3 (es j) (es j); let wj := dot3 (et j) (et j); let vj := dot3 (es j) (et j)
    F i * (bp (p i) (q i) + ((1 + q i) ^ 2 * ui + p i ^ 2 * wi - 2 * p i * (1 + q i) * vi) / bp (p i) (q i)) =
    F j * (bm (p j) (q j) + ((1 - q j) ^ 2 * uj + p j ^ 2 * wj + 2 * p j * (1 - q j) * vj) / bm (p j) (q j))
  -- Positive semidefiniteness of the second variation `Q_side(α, β) ≥ 0` at a local minimizer
  hQ_psd : ∀ α β : Fin n → ℝ,
    0 ≤ prismQSide (by omega : 0 < n) F (fun i =>
      { p := p i, q := q i, u := dot3 (es i) (es i), w := dot3 (et i) (et i),
        v := dot3 (es i) (et i), B := b ^ 2 }) α β

namespace StationaryUnitPrism

def B {n : ℕ} (P : StationaryUnitPrism n) : ℝ := P.b ^ 2

def signedFace {n : ℕ} (P : StationaryUnitPrism n) (i : Fin n) : SignedFaceVars where
  p := P.p i
  q := P.q i
  u := dot3 (P.es i) (P.es i)
  w := dot3 (P.et i) (P.et i)
  v := dot3 (P.es i) (P.et i)
  B := P.B

def normFace {n : ℕ} (P : StationaryUnitPrism n) (i : Fin n) : FaceVars :=
  (P.signedFace i).toFaceVars

theorem B_bounds {n : ℕ} (P : StationaryUnitPrism n) :
    0 ≤ P.B ∧ P.B ≤ 4 / 9 ∧ P.B < 1 := by
  have h1 := cap_tilt_B_le_four_ninths P.hb0 P.hcap_mid
  unfold B
  refine ⟨sq_nonneg _, h1.2, by linarith [h1.2]⟩

private theorem dot3_comb_left (a b : ℝ) (u v w : Vec3) :
    dot3 (a * u.1 + b * v.1, a * u.2.1 + b * v.2.1, a * u.2.2 + b * v.2.2) w =
    a * dot3 u w + b * dot3 v w := by
  unfold dot3; ring

private theorem dot3_comb_both (a1 b1 a2 b2 : ℝ) (u1 v1 u2 v2 : Vec3) :
    dot3 (a1 * u1.1 + b1 * v1.1, a1 * u1.2.1 + b1 * v1.2.1, a1 * u1.2.2 + b1 * v1.2.2)
         (a2 * u2.1 + b2 * v2.1, a2 * u2.2.1 + b2 * v2.2.1, a2 * u2.2.2 + b2 * v2.2.2) =
    a1 * a2 * dot3 u1 u2 + a1 * b2 * dot3 u1 v2 + b1 * a2 * dot3 v1 u2 + b1 * b2 * dot3 v1 v2 := by
  unfold dot3; ring

theorem dp_dm_eq {n : ℕ} (P : StationaryUnitPrism n) (i : Fin n) :
    P.dp_g i = (P.signedFace i).dp ∧ P.dm_g i = (P.signedFace i).dm ∧
    P.kp_g i = (P.signedFace i).kp ∧ P.km_g i = (P.signedFace i).km ∧
    P.b * (P.N i).1 = (P.signedFace i).X ∧
    P.c_cap * (P.N i).2.2 = (P.signedFace i).Z ∧
    P.B = (P.signedFace i).X + (P.signedFace i).kp * (P.signedFace i).km *
      ((P.signedFace i).gp * (P.signedFace i).gm + (P.signedFace i).c) / 2 := by
  let sf := P.signedFace i
  have hp1 : |P.p i| < 1 := by linarith [P.hpq i, abs_nonneg (P.q i)]
  have h1pp : 0 < 1 + P.p i := by linarith [(abs_lt.mp hp1).1]
  have h1mp : 0 < 1 - P.p i := by linarith [(abs_lt.mp hp1).2]
  have hgp_pos : 0 < sf.gp := by
    dsimp only [sf, signedFace]; unfold SignedFaceVars.gp
    have h1 : 0 ≤ P.q i ^ 2 / (3 * (1 + P.p i)) := div_nonneg (sq_nonneg _) (by linarith)
    linarith [(abs_lt.mp hp1).2]
  have hgm_pos : 0 < sf.gm := by
    dsimp only [sf, signedFace]; unfold SignedFaceVars.gm
    have h1 : 0 ≤ P.q i ^ 2 / (3 * (1 - P.p i)) := div_nonneg (sq_nonneg _) (by linarith)
    linarith [(abs_lt.mp hp1).1]
  let lp : Vec3 :=
    ((P.et i).1 - (P.q i / (1 + P.p i)) * (P.es i).1,
     (P.et i).2.1 - (P.q i / (1 + P.p i)) * (P.es i).2.1,
     (P.et i).2.2 - (P.q i / (1 + P.p i)) * (P.es i).2.2)
  let lm : Vec3 :=
    (-(P.et i).1 - (P.q i / (1 - P.p i)) * (P.es i).1,
     -(P.et i).2.1 - (P.q i / (1 - P.p i)) * (P.es i).2.1,
     -(P.et i).2.2 - (P.q i / (1 - P.p i)) * (P.es i).2.2)
  have hlpN : dot3 lp (P.N i) = 0 := by
    have h1 : dot3 lp (P.N i) = dot3 (P.et i) (P.N i) - (P.q i / (1 + P.p i)) * dot3 (P.es i) (P.N i) := by
      dsimp only [lp]; unfold dot3; ring
    rw [h1, P.hetN i, P.hesN i]; ring
  have hlmN : dot3 lm (P.N i) = 0 := by
    have h1 : dot3 lm (P.N i) = -dot3 (P.et i) (P.N i) - (P.q i / (1 - P.p i)) * dot3 (P.es i) (P.N i) := by
      dsimp only [lm]; unfold dot3; ring
    rw [h1, P.hetN i, P.hesN i]; ring
  have hNlp : dot3 (P.N i) lp = 0 := by
    rw [show dot3 (P.N i) lp = dot3 lp (P.N i) by unfold dot3; ring, hlpN]
  have hNlm : dot3 (P.N i) lm = 0 := by
    rw [show dot3 (P.N i) lm = dot3 lm (P.N i) by unfold dot3; ring, hlmN]
  have hlp2 : dot3 lp lp = sf.wp := by
    dsimp only [lp, sf, signedFace]; unfold SignedFaceVars.wp dot3; ring
  have hlm2 : dot3 lm lm = sf.wm := by
    dsimp only [lm, sf, signedFace]; unfold SignedFaceVars.wm dot3; ring
  have hlpm : dot3 lp lm = sf.c := by
    dsimp only [lp, lm, sf, signedFace]; unfold SignedFaceVars.c dot3
    have hne1 : 1 + P.p i ≠ 0 := ne_of_gt h1pp
    have hne2 : 1 - P.p i ≠ 0 := ne_of_gt h1mp
    have hne3 : 1 - P.p i ^ 2 ≠ 0 := by nlinarith
    field_simp [hne1, hne2, hne3]; ring
  have hNp_sq : (1 - P.dp_g i) ^ 2 + P.kp_g i ^ 2 * sf.wp = 1 := by
    have h1 : dot3 (P.b, 0, P.c_cap) (P.b, 0, P.c_cap) = 1 := by
      unfold dot3; linarith [P.hbc]
    rw [P.hNp_decomp i, dot3_comb_both, P.hN_unit i, hNlp, hlpN, hlp2] at h1
    ring_nf at h1 ⊢; linarith
  have hNm_sq : (1 - P.dm_g i) ^ 2 + P.km_g i ^ 2 * sf.wm = 1 := by
    have h1 : dot3 (P.b, 0, -P.c_cap) (P.b, 0, -P.c_cap) = 1 := by
      unfold dot3; linarith [P.hbc]
    rw [P.hNm_decomp i, dot3_comb_both, P.hN_unit i, hNlm, hlmN, hlm2] at h1
    ring_nf at h1 ⊢; linarith
  have hdp_val : P.dp_g i = sf.dp :=
    cap_tangential_identities hgp_pos (P.hdp_pos i) (P.hdp_eq i) hNp_sq
  have hdm_val : P.dm_g i = sf.dm :=
    cap_tangential_identities hgm_pos (P.hdm_pos i) (P.hdm_eq i) hNm_sq
  have hkp_val : P.kp_g i = sf.kp := by
    unfold SignedFaceVars.kp
    have hgp_def : sf.gp = 1 - P.p i / 3 + P.q i ^ 2 / (3 * (1 + P.p i)) := rfl
    rw [← hdp_val, P.hdp_eq i, ← hgp_def]
    field_simp [ne_of_gt hgp_pos]
  have hkm_val : P.km_g i = sf.km := by
    unfold SignedFaceVars.km
    have hgm_def : sf.gm = 1 + P.p i / 3 + P.q i ^ 2 / (3 * (1 - P.p i)) := rfl
    rw [← hdm_val, P.hdm_eq i, ← hgm_def]
    field_simp [ne_of_gt hgm_pos]
  have hdot_p : dot3 (P.b, 0, P.c_cap) (P.N i) = 1 - sf.dp := by
    rw [P.hNp_decomp i, dot3_comb_left, P.hN_unit i, hlpN, hdp_val]; ring
  have hdot_m : dot3 (P.b, 0, -P.c_cap) (P.N i) = 1 - sf.dm := by
    rw [P.hNm_decomp i, dot3_comb_left, P.hN_unit i, hlmN, hdm_val]; ring
  have hX_eq : P.b * (P.N i).1 = sf.X := by
    unfold dot3 at hdot_p hdot_m; unfold SignedFaceVars.X; linarith
  have hZ_eq : P.c_cap * (P.N i).2.2 = sf.Z := by
    unfold dot3 at hdot_p hdot_m; unfold SignedFaceVars.Z; linarith
  have hdot_pm : (1 - sf.dp) * (1 - sf.dm) + sf.kp * sf.km * sf.c = 2 * P.B - 1 := by
    have h1 : dot3 (P.b, 0, P.c_cap) (P.b, 0, -P.c_cap) = 2 * P.B - 1 := by
      unfold dot3 B; linarith [P.hbc]
    rw [P.hNp_decomp i, P.hNm_decomp i, dot3_comb_both, P.hN_unit i, hNlm, hlpN, hlpm,
        hdp_val, hdm_val, hkp_val, hkm_val] at h1
    linarith
  have hB_id : P.B = sf.X + sf.kp * sf.km * (sf.gp * sf.gm + sf.c) / 2 :=
    cap_dot_B_identity (by rw [← hdp_val, ← hkp_val]; exact P.hdp_eq i)
      (by rw [← hdm_val, ← hkm_val]; exact P.hdm_eq i) rfl hdot_pm
  exact ⟨hdp_val, hdm_val, hkp_val, hkm_val, hX_eq, hZ_eq, hB_id⟩

/-- Exact cap-area sum `Fp + Fm = ∑ F_i a_i / 2`, volume identity `V = ∑ F_i A_i`, and `Fp + Fm ≤ 6 V / 5`. -/
theorem cap_and_volume_identities {n : ℕ} (P : StationaryUnitPrism n) :
    P.Fp + P.Fm = ∑ i : Fin n, P.F i * (P.signedFace i).a / 2 ∧
    ∑ i : Fin n, P.F i * (P.signedFace i).A = P.V ∧
    P.Fp + P.Fm ≤ 6 * P.V / 5 := by
  have hFc : P.Fp + P.Fm = ∑ i : Fin n, P.F i * (P.signedFace i).a / 2 := by
    rw [P.hFp_tri, P.hFm_tri, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold signedFace SignedFaceVars.a ap am; ring
  have hvol : ∑ i : Fin n, P.F i * (P.signedFace i).A = P.V := by
    have h3 : 3 * ∑ i : Fin n, P.F i * (P.signedFace i).A =
        (∑ i : Fin n, P.F i * (P.signedFace i).a / 2) + ∑ i : Fin n, P.F i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold signedFace SignedFaceVars.A SignedFaceVars.a A_q; ring
    linarith [P.hS_eq_3V]
  have hFc_le : P.Fp + P.Fm ≤ 6 * P.V / 5 := by
    rw [hFc, ← hvol, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have hq1 : (P.q i) ^ 2 ≤ 1 := by
      have : |P.q i| < 1 := by linarith [P.hpq i, abs_nonneg (P.p i)]
      nlinarith [sq_abs (P.q i), abs_nonneg (P.q i)]
    have ha_le : (P.signedFace i).a ≤ 4 / 3 := by
      unfold signedFace SignedFaceVars.a a_q
      nlinarith [sq_nonneg (P.p i)]
    have hface : (P.signedFace i).a / 2 ≤ 6 * (P.signedFace i).A / 5 := by
      unfold signedFace SignedFaceVars.A SignedFaceVars.a A_q
      unfold signedFace SignedFaceVars.a at ha_le
      linarith
    have hFi := P.hF_pos i
    have := mul_le_mul_of_nonneg_left hface (le_of_lt hFi)
    linarith
  exact ⟨hFc, hvol, hFc_le⟩

/-- Derivation of all four global moment identities (`I1, I2, I3, Ic`) and `I3 ≤ I3ub`. -/
theorem global_moments {n : ℕ} (P : StationaryUnitPrism n) :
    ∑ i : Fin n, P.F i * (P.normFace i).A = P.V ∧
    ∑ i : Fin n, P.F i * (P.normFace i).I1 = 0 ∧
    ∑ i : Fin n, P.F i * (P.normFace i).I2 = 0 ∧
    ∑ i : Fin n, P.F i * (P.signedFace i).I3 = 0 ∧
    ∑ i : Fin n, P.F i * (P.normFace i).Ic = 0 ∧
    (∀ i : Fin n, (P.signedFace i).I3 ≤ (P.normFace i).I3ub) := by
  obtain ⟨hFc, hvol_s, _⟩ := P.cap_and_volume_identities
  have hB := P.B_bounds
  have h1mB : 0 < 1 - P.B := by linarith [hB.2.2]
  have hvol : ∑ i : Fin n, P.F i * (P.normFace i).A = P.V := by
    rw [← hvol_s]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinv := SignedFaceVars.toFaceVars_invariance (P.signedFace i) (P.hpq i) 1 0
    rw [normFace, hinv.2.1]
  have hI1 : ∑ i : Fin n, P.F i * (P.normFace i).I1 = 0 := by
    have hMink_x : P.Fp * P.b + P.Fm * P.b + ∑ i : Fin n, P.F i * (P.N i).1 = 0 := by
      have hm := P.hMink (1, 0, 0)
      unfold dot3 at hm
      simp only [one_mul, zero_mul, add_zero] at hm
      exact hm
    have h1 : ∑ i : Fin n, P.F i * (P.normFace i).I1 =
        P.b * (P.Fp * P.b + P.Fm * P.b + ∑ i : Fin n, P.F i * (P.N i).1) := by
      have hterm : ∀ i : Fin n, P.F i * (P.normFace i).I1 =
          P.F i * (P.b * (P.N i).1) + P.b ^ 2 * (P.F i * (P.signedFace i).a / 2) := by
        intro i
        have hinv := SignedFaceVars.toFaceVars_invariance (P.signedFace i) (P.hpq i) 1 0
        have hdp := P.dp_dm_eq i
        rw [normFace, hinv.2.2.2.2.2.2.2.2.1]
        unfold SignedFaceVars.I1
        rw [← hdp.2.2.2.2.1]; unfold signedFace B; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← hFc]
      have hpull : ∑ x : Fin n, P.F x * (P.b * (P.N x).1) = P.b * ∑ x : Fin n, P.F x * (P.N x).1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hpull]; ring
    rw [h1, hMink_x, mul_zero]
  have hI2 : ∑ i : Fin n, P.F i * (P.normFace i).I2 = 0 := by
    have hm1 := P.hSecondMom (1, 0, 0)
    unfold dot3 at hm1
    simp only [one_mul, zero_mul, add_zero, mul_one] at hm1
    have hterm : ∀ i : Fin n, P.F i * (P.normFace i).I2 =
        P.B * (P.F i * (P.N i).1 ^ 2) - P.B * (P.F i * (P.signedFace i).A) +
        P.B ^ 2 * (P.F i * (P.signedFace i).a / 2) := by
      intro i
      have hinv := SignedFaceVars.toFaceVars_invariance (P.signedFace i) (P.hpq i) 1 0
      have hdp := P.dp_dm_eq i
      rw [normFace, hinv.2.2.2.2.2.2.2.2.2.1]
      unfold SignedFaceVars.I2
      rw [← hdp.2.2.2.2.1]; unfold signedFace B; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hvol_s, ← hFc]
    have hmul : P.B * (P.Fp * P.b ^ 2 + P.Fm * P.b ^ 2 + ∑ i : Fin n, P.F i * (P.N i).1 ^ 2) = P.B * P.V :=
      congrArg (fun t => P.B * t) hm1
    unfold B at hmul ⊢; linarith
  have hI3 : ∑ i : Fin n, P.F i * (P.signedFace i).I3 = 0 := by
    have hm3 := P.hSecondMom (0, 0, 1)
    unfold dot3 at hm3
    simp only [zero_mul, one_mul, zero_add, mul_one] at hm3
    have hc2 : P.c_cap ^ 2 = 1 - P.B := by unfold B; linarith [P.hbc]
    have hterm : ∀ i : Fin n, P.F i * (P.signedFace i).I3 =
        P.F i * (P.N i).2.2 ^ 2 + (1 - P.B) * (P.F i * (P.signedFace i).a / 2) -
        P.F i * (P.signedFace i).A := by
      intro i
      have hdp := P.dp_dm_eq i
      unfold SignedFaceVars.I3
      rw [← hdp.2.2.2.2.2.1, mul_pow, hc2]
      have hdiv : (1 - P.B) * (P.N i).2.2 ^ 2 / (1 - P.B) = (P.N i).2.2 ^ 2 := by
        field_simp [ne_of_gt h1mB]
      have hBf : (P.signedFace i).B = P.B := rfl
      rw [hBf, hdiv]
      unfold signedFace SignedFaceVars.A SignedFaceVars.a A_q a_q; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hFc, hvol_s]
    rw [neg_sq, hc2] at hm3
    linarith
  have hIc : ∑ i : Fin n, P.F i * (P.normFace i).Ic = 0 := by
    have hsum2 : ∑ i : Fin n, P.F i * (P.normFace i).Ic =
        2 * ((∑ i : Fin n, (P.F i * ap (P.p i) (P.q i) / 4) * (P.km_g i - (1 - P.b ^ 2))) +
             (∑ i : Fin n, (P.F i * am (P.p i) (P.q i) / 4) * (P.kp_g i - (1 - P.b ^ 2)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinv := SignedFaceVars.toFaceVars_invariance (P.signedFace i) (P.hpq i) 1 0
      have hdp := P.dp_dm_eq i
      rw [normFace, hinv.2.2.2.2.2.2.2.2.2.2.2.1]
      unfold SignedFaceVars.Ic SignedFaceVars.k SignedFaceVars.m
      rw [hdp.2.2.1, hdp.2.2.2.1]
      unfold signedFace SignedFaceVars.a ap am B; ring
    rw [hsum2, P.hcap_mom_p, P.hcap_mom_m]; ring
  have hI3_le : ∀ i : Fin n, (P.signedFace i).I3 ≤ (P.normFace i).I3ub := by
    intro i
    have hinv := SignedFaceVars.toFaceVars_invariance (P.signedFace i) (P.hpq i) 1 0
    have hdp := P.dp_dm_eq i
    rw [normFace, hinv.2.2.2.2.2.2.2.2.2.2.1]
    have hnorm_le : (P.N i).1 ^ 2 + (P.N i).2.2 ^ 2 ≤ 1 := by
      have h1 := P.hN_unit i; unfold dot3 at h1; nlinarith [sq_nonneg (P.N i).2.1]
    have hunit : (P.signedFace i).X ^ 2 + P.B * (P.signedFace i).Z ^ 2 / (1 - P.B) ≤ P.B :=
      cap_frame_unit_normal_bound hB.1 hB.2.2 rfl (by unfold B; linarith [P.hbc])
        hnorm_le hdp.2.2.2.2.1.symm hdp.2.2.2.2.2.1.symm
    have hinvB := inv_one_sub_B_bound hB.2.2 hunit
    unfold SignedFaceVars.I3 SignedFaceVars.I3ub signedFace
    dsimp only [signedFace] at hinvB ⊢
    linarith
  exact ⟨hvol, hI1, hI2, hI3, hIc, hI3_le⟩

private theorem side_local_psd {n : ℕ} (P : StationaryUnitPrism n) (i : Fin n) :
    0 ≤ (P.signedFace i).Qtt ∧ 0 ≤ (P.signedFace i).Qss ∧
    (P.signedFace i).T0 ^ 2 ≤ 36 * (P.signedFace i).Qtt * (P.signedFace i).Qss := by
  let sf := P.signedFace i
  have hFi := P.hF_pos i
  have hlocal_psd : ∀ x y : ℝ,
      0 ≤ x ^ 2 * sf.Qtt + 2 * x * y * (sf.T0 / 6) + y ^ 2 * sf.Qss := by
    intro x y
    have hn : 0 < n := by have := P.hn6; omega
    let α : Fin n → ℝ := fun k => if k = i then x else 0
    let β : Fin n → ℝ := fun k => if k = i then y else 0
    have hq := P.hQ_psd α β
    have hne : nextFin hn i ≠ i := by
      intro heq
      have hval : (i.val + 1) % n = i.val := congrArg Fin.val heq
      have := P.hn6
      by_cases hi : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hi] at hval; omega
      · have hi1 : i.val + 1 = n := by omega
        rw [hi1, Nat.mod_self] at hval; omega
    have hdiag :
        ∑ k : Fin n,
          (P.F k / 2) * (α k ^ 2 * (P.signedFace k).Qtt +
            2 * α k * β k * ((P.signedFace k).T0 / 6) + β k ^ 2 * (P.signedFace k).Qss) =
        (P.F i / 2) * (x ^ 2 * sf.Qtt + 2 * x * y * (sf.T0 / 6) + y ^ 2 * sf.Qss) := by
      rw [Finset.sum_eq_single i]
      · simp [α, β, sf]
      · intro k _ hki; simp [α, β, hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hedge0 :
        (∑ k : Fin n,
          let j := nextFin hn k
          let Bk := α k * (1 + (P.signedFace k).q) + β k * (P.signedFace k).p
          let Ak := α k * (-(P.signedFace k).p / 3) + β k * (1 - (P.signedFace k).q / 3)
          let Bj := α j * (1 - (P.signedFace j).q) - β j * (P.signedFace j).p
          let Aj := α j * (-(P.signedFace j).p / 3) + β j * (-1 - (P.signedFace j).q / 3)
          (P.F k * (P.signedFace k).Ap / 4) * (Ak * Aj + Bk * Bj / 3)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [α, β, hne]
      · simp [α, β, hki]
    unfold prismQSide at hq
    change (∑ k : Fin n,
      (P.F k / 2) * (α k ^ 2 * (P.signedFace k).Qtt +
        2 * α k * β k * ((P.signedFace k).T0 / 6) + β k ^ 2 * (P.signedFace k).Qss)) +
      (∑ k : Fin n,
        let j := nextFin hn k
        let Bk := α k * (1 + (P.signedFace k).q) + β k * (P.signedFace k).p
        let Ak := α k * (-(P.signedFace k).p / 3) + β k * (1 - (P.signedFace k).q / 3)
        let Bj := α j * (1 - (P.signedFace j).q) - β j * (P.signedFace j).p
        let Aj := α j * (-(P.signedFace j).p / 3) + β j * (-1 - (P.signedFace j).q / 3)
        (P.F k * (P.signedFace k).Ap / 4) * (Ak * Aj + Bk * Bj / 3)) ≥ 0 at hq
    rw [hdiag, hedge0, add_zero] at hq
    nlinarith only [hq, hFi]
  have hQtt_sf : 0 ≤ sf.Qtt := by have := hlocal_psd 1 0; linarith
  have hQss_sf : 0 ≤ sf.Qss := by have := hlocal_psd 0 1; linarith
  have hPR_sf : sf.T0 ^ 2 ≤ 36 * sf.Qtt * sf.Qss := by
    by_cases hqss0 : sf.Qss = 0
    · have hT0 : sf.T0 = 0 := by
        by_contra hne
        have h1 := hlocal_psd 1 (-(3 * (sf.Qtt + 1) / (sf.T0 / 6)))
        rw [hqss0] at h1
        have hTne : sf.T0 / 6 ≠ 0 := by intro h; apply hne; linarith
        have hcalc : 2 * 1 * (-(3 * (sf.Qtt + 1) / (sf.T0 / 6))) * (sf.T0 / 6) =
            -6 * (sf.Qtt + 1) := by field_simp [hTne]; ring
        linarith only [h1, hcalc, hQtt_sf]
      rw [hT0, hqss0]; norm_num
    · have hqss_pos : 0 < sf.Qss := lt_of_le_of_ne hQss_sf (Ne.symm hqss0)
      have h1 := hlocal_psd (6 * sf.Qss) (-sf.T0)
      have hident : (6 * sf.Qss) ^ 2 * sf.Qtt + 2 * (6 * sf.Qss) * (-sf.T0) * (sf.T0 / 6) +
          (-sf.T0) ^ 2 * sf.Qss = sf.Qss * (36 * sf.Qtt * sf.Qss - sf.T0 ^ 2) := by ring
      rw [hident] at h1
      have hnn := nonneg_of_mul_nonneg_right h1 hqss_pos
      linarith
  exact ⟨hQtt_sf, hQss_sf, hPR_sf⟩

/-- Derivation of `FaceVars.Feasible` on EVERY side face `i : Fin n` whenever `V ≤ 4√3`! -/
private theorem area_le {n : ℕ} (P : StationaryUnitPrism n) (i : Fin n) : P.F i ≤ 3 * P.V / 4 := by
    let m := n + 2
    let Fall : Fin m → ℝ := fun k =>
      if h0 : k.val = 0 then P.Fp else if h1 : k.val = 1 then P.Fm else P.F ⟨k.val - 2, by omega⟩
    let Nall : Fin m → Vec3 := fun k =>
      if h0 : k.val = 0 then (P.b, 0, P.c_cap)
      else if h1 : k.val = 1 then (P.b, 0, -P.c_cap)
      else P.N ⟨k.val - 2, by omega⟩
    let idx : Fin m := ⟨i.val + 2, by omega⟩
    have hsum_split : ∀ (g : Fin m → ℝ),
        ∑ k : Fin m, g k = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + ∑ j : Fin n, g ⟨j.val + 2, by omega⟩ := by
      intro g
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : (0 : Fin m) = ⟨0, by omega⟩ := rfl
      have h1 : Fin.succ (0 : Fin (n + 1)) = ⟨1, by omega⟩ := rfl
      have htail : ∑ j : Fin n, g (Fin.succ (Fin.succ j)) = ∑ j : Fin n, g ⟨j.val + 2, by omega⟩ :=
        Finset.sum_congr rfl fun j _ => rfl
      rw [h0, h1, htail]; ring
    have hF_nn : ∀ k : Fin m, 0 ≤ Fall k := by
      intro k; dsimp only [Fall]; split_ifs
      · exact le_of_lt P.hFp_pos
      · exact le_of_lt P.hFm_pos
      · exact le_of_lt (P.hF_pos _)
    have hsumF : ∑ k : Fin m, Fall k = 3 * P.V := by
      rw [hsum_split]; simp [Fall]; exact P.hS_eq_3V
    have hsum1 : ∑ k : Fin m, Fall k * dot3 (Nall idx) (Nall k) = 0 := by
      rw [hsum_split]; simp [Fall, Nall, idx]; exact P.hMink (P.N i)
    have hsum2 : ∑ k : Fin m, Fall k * (dot3 (Nall idx) (Nall k)) ^ 2 = P.V := by
      rw [hsum_split]; simp [Fall, Nall, idx]
      have h2 := P.hSecondMom (P.N i)
      rw [P.hN_unit i, mul_one] at h2
      exact h2
    have hNi : dot3 (Nall idx) (Nall idx) = 1 := by simp [Nall, idx]; exact P.hN_unit i
    have hbound := face_area_le_three_fourths_V idx Fall hF_nn Nall hNi P.V hsumF hsum1 hsum2
    simpa [Fall, idx] using hbound

theorem side_feasible {n : ℕ} (P : StationaryUnitPrism n) (hV : P.V ≤ 4 * Real.sqrt 3) (i : Fin n) :
    (P.normFace i).Feasible ∧ P.F i * (P.normFace i).H = 4 := by
  let sf := P.signedFace i
  let f := P.normFace i
  have hpqi := P.hpq i
  obtain ⟨h_a, _, h_det_inv, hQtt_eq, hQss_eq, hT0_eq, hX_eq, hZ2_eq, _, _, _, _, hBprod_eq, _⟩ :=
    SignedFaceVars.toFaceVars_invariance sf hpqi 1 0
  obtain ⟨_, _, hkp_eq, hkm_eq, hX_dp, hZ_dp, hB_dp⟩ := P.dp_dm_eq i
  have hB := P.B_bounds
  have hFi := P.hF_pos i
  -- 1. Dual-basis Gram determinant: `u w - v² = (4 / F_i)²`!
  have hdet_eq : sf.u * sf.w - sf.v ^ 2 = (4 / P.F i) ^ 2 := by
    have hgram := dual_basis_gram_det (P.hN_unit i) (P.hesN i) (P.hetN i) (P.hUsN i) (P.hVsN i)
      (P.hesUs i) (P.hesVs i) (P.hetUs i) (P.hetVs i)
    rw [P.hF_area i] at hgram
    have hFne : P.F i ≠ 0 := ne_of_gt hFi
    have hgram' : (sf.u * sf.w - sf.v ^ 2) * (P.F i / 4) ^ 2 = 1 := hgram
    field_simp [hFne]
    linarith only [hgram', show (sf.u * sf.w - sf.v ^ 2) * P.F i ^ 2 = 16 * ((sf.u * sf.w - sf.v ^ 2) * (P.F i / 4) ^ 2) by ring]
  have hdet_f : f.u * f.w - f.v ^ 2 = (4 / P.F i) ^ 2 := by
    rw [show f.u * f.w - f.v ^ 2 = sf.u * sf.w - sf.v ^ 2 from h_det_inv, hdet_eq]
  have hFH : P.F i * f.H = 4 := by
    unfold FaceVars.H
    rw [hdet_f, Real.sqrt_sq (by positivity : 0 ≤ 4 / P.F i)]
    field_simp [ne_of_gt hFi]
  -- 2. Face area upper bound `F_i ≤ 3 V / 4` -> `H² ≥ 16/27`!
  have hFi_le := P.area_le i
  have hdet16 : 16 / 27 ≤ f.u * f.w - f.v ^ 2 := by
    have hH2 := H_sq_ge_16_over_27 hFi (le_of_lt P.hVpos) hFi_le hV hFH
    have hsq : f.H ^ 2 = f.u * f.w - f.v ^ 2 := by
      unfold FaceVars.H
      rw [hdet_f, Real.sq_sqrt (by positivity : 0 ≤ (4 / P.F i) ^ 2)]
    exact hsq ▸ hH2
  -- 3. Triangle-area bound `F_i a_i / 2 ≤ Fc / 3` + `Fc ≤ 6 V / 5` + `V ≤ 7` -> `H ≥ 5 a / 7`!
  have hdet57 : (5 * f.a / 7) ^ 2 ≤ f.u * f.w - f.v ^ 2 := by
    have hV7 : P.V ≤ 7 := by
      have h4sq : (4 * Real.sqrt 3) ^ 2 = 48 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith only [h4sq, hV, P.hVpos, Real.sqrt_nonneg 3]
    have ha_nn : 0 ≤ f.a := by
      rw [show f.a = sf.a from h_a]
      unfold sf signedFace SignedFaceVars.a a_q
      have hp1 : (P.p i) ^ 2 ≤ 1 := by
        have : |P.p i| < 1 := by linarith only [hpqi, abs_nonneg (P.q i)]
        nlinarith only [this, sq_abs (P.p i), abs_nonneg (P.p i)]
      linarith only [hp1, sq_nonneg (P.q i)]
    have htri : P.F i * f.a / 2 ≤ (P.Fp + P.Fm) / 3 := by
      have h1 := P.hTp_le i
      have h2 := P.hTm_le i
      have hsum : P.F i * f.a / 2 = P.F i * ap (P.p i) (P.q i) / 4 + P.F i * am (P.p i) (P.q i) / 4 := by
        rw [show f.a = sf.a from h_a]
        unfold sf signedFace SignedFaceVars.a ap am; ring
      linarith only [h1, h2, hsum]
    have hFc := P.cap_and_volume_identities.2.2
    have hHge := H_ge_5a_over_7 hFi P.hVpos hV7 ha_nn hFc htri hFH
    have hsq : f.H ^ 2 = f.u * f.w - f.v ^ 2 := by
      unfold FaceVars.H
      rw [hdet_f, Real.sq_sqrt (by positivity : 0 ≤ (4 / P.F i) ^ 2)]
    have h5a : 0 ≤ 5 * f.a / 7 := by positivity
    rw [← hsq]
    exact pow_le_pow_left₀ h5a hHge 2
  -- 4. Local 2x2 PSD (`Qtt ≥ 0`, `Qss ≥ 0`, `T0² ≤ 36 Qtt Qss`) directly from `P.side_local_psd`!
  obtain ⟨hQtt_sf, hQss_sf, hPR_sf⟩ := P.side_local_psd i
  have hQtt : 0 ≤ f.Qtt := by rw [show f.Qtt = sf.Qtt from hQtt_eq]; exact hQtt_sf
  have hQss : 0 ≤ f.Qss := by rw [show f.Qss = sf.Qss from hQss_eq]; exact hQss_sf
  have hPR : f.T0 ^ 2 ≤ 36 * f.Qtt * f.Qss := by
    rw [show f.T0 = (signOf sf.p * signOf sf.q) * sf.T0 from hT0_eq,
        show f.Qtt = sf.Qtt from hQtt_eq, show f.Qss = sf.Qss from hQss_eq,
        mul_pow, mul_pow, signOf_sq, signOf_sq]
    linarith only [hPR_sf]
  -- 5. Cap unit-normal bound, `B`-identity, and cap middle-third vertex bounds!
  have hnorm_le : (P.N i).1 ^ 2 + (P.N i).2.2 ^ 2 ≤ 1 := by
    have h1 := P.hN_unit i; unfold dot3 at h1
    have hsq1 : (P.N i).1 ^ 2 = (P.N i).1 * (P.N i).1 := sq _
    have hsq2 : (P.N i).2.1 ^ 2 = (P.N i).2.1 * (P.N i).2.1 := sq _
    have hsq3 : (P.N i).2.2 ^ 2 = (P.N i).2.2 * (P.N i).2.2 := sq _
    linarith only [h1, hsq1, hsq2, hsq3, sq_nonneg (P.N i).2.1]
  have hunit_sf : sf.X ^ 2 + P.B * sf.Z ^ 2 / (1 - P.B) ≤ P.B :=
    cap_frame_unit_normal_bound hB.1 hB.2.2 rfl (by unfold B; linarith only [P.hbc])
      hnorm_le hX_dp.symm hZ_dp.symm
  have hunit : f.X ^ 2 + f.B * f.Z ^ 2 / (1 - f.B) ≤ f.B := by
    have hBf : f.B = P.B := rfl
    rw [show f.X = sf.X from hX_eq, show f.Z ^ 2 = sf.Z ^ 2 from hZ2_eq, hBf]; exact hunit_sf
  have hB_eq : f.B = f.X + f.kp * f.km * (f.gp * f.gm + f.c) / 2 := by
    have hBf : f.B = P.B := rfl
    rw [hBf, show f.X = sf.X from hX_eq,
        show f.kp * f.km * (f.gp * f.gm + f.c) = sf.kp * sf.km * (sf.gp * sf.gm + sf.c) from hBprod_eq]
    exact hB_dp
  have hcap3 := SignedFaceVars.toFaceVars_cap_bounds sf hpqi
    (by rw [← hkp_eq]; exact P.hcap_vert_m i)
    (by rw [← hkm_eq]; exact P.hcap_vert_p i)
  have hp1 : |P.p i| < 1 := by linarith only [hpqi, abs_nonneg (P.q i)]
  have hu_nn : 0 ≤ dot3 (P.es i) (P.es i) := by
    unfold dot3; exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hw_nn : 0 ≤ dot3 (P.et i) (P.et i) := by
    unfold dot3; exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hfeas : f.Feasible := {
    hp0 := abs_nonneg _
    hp1 := hp1
    hr0 := div_nonneg (abs_nonneg (P.q i)) (sub_nonneg.mpr hp1.le)
    hr1 := by change |P.q i| / (1 - |P.p i|) < 1; rw [div_lt_one (by linarith only [hp1])]; linarith only [hpqi]
    hu := hu_nn
    hw := hw_nn
    hdet16 := hdet16
    hdet57 := hdet57
    hQtt := hQtt
    hQss := hQss
    hPR := hPR
    hB0 := hB.1
    hB_le := hB.2.1
    hB_eq := hB_eq
    hunit := hunit
    hkp3 := hcap3.1
    hkm3 := hcap3.2
  }
  exact ⟨hfeas, hFH⟩

theorem Ap_nonneg {n : ℕ} (P : StationaryUnitPrism n) (i : Fin n) :
    0 ≤ (P.signedFace i).Ap := by
  have hpqi := P.hpq i
  have hq1 : |P.q i| < 1 := by linarith [abs_nonneg (P.p i)]
  have hbp : 0 < bp (P.p i) (P.q i) := by
    unfold bp
    have h1 : 1 + P.q i > 0 := by linarith [(abs_lt.mp hq1).1]
    have h2 : 1 - P.q i / 3 > 0 := by linarith [(abs_lt.mp hq1).2]
    have hfac : 1 + (P.p i ^ 2 - P.q i ^ 2) / 3 + 2 * P.q i / 3 =
        (1 + P.q i) * (1 - P.q i / 3) + P.p i ^ 2 / 3 := by ring
    nlinarith [sq_nonneg (P.p i)]
  have hNsp : 0 ≤ (P.signedFace i).Nsp := by
    unfold signedFace SignedFaceVars.Nsp
    have hvec : (1 + P.q i) ^ 2 * dot3 (P.es i) (P.es i) + P.p i ^ 2 * dot3 (P.et i) (P.et i) -
        2 * P.p i * (1 + P.q i) * dot3 (P.es i) (P.et i) =
        dot3 ((1 + P.q i) * (P.es i).1 - P.p i * (P.et i).1,
              (1 + P.q i) * (P.es i).2.1 - P.p i * (P.et i).2.1,
              (1 + P.q i) * (P.es i).2.2 - P.p i * (P.et i).2.2)
             ((1 + P.q i) * (P.es i).1 - P.p i * (P.et i).1,
              (1 + P.q i) * (P.es i).2.1 - P.p i * (P.et i).2.1,
              (1 + P.q i) * (P.es i).2.2 - P.p i * (P.et i).2.2) := by
      unfold dot3; ring
    rw [hvec]; unfold dot3
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  unfold signedFace SignedFaceVars.Ap
  exact add_nonneg (le_of_lt hbp) (div_nonneg hNsp (le_of_lt hbp))

/-- Cyclic second-variation decoupling directly on `StationaryUnitPrism n` (`n ≥ 7`, `ρ = 7/8`). -/
theorem cyclic_J_n7 {n : ℕ} (P : StationaryUnitPrism n) (hn7 : 7 ≤ n) (θ' : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, P.F i * (P.normFace i).J_rho (7 / 8) (θ' i) :=
  cyclic_second_variation_nonneg_n7 hn7 P.F P.signedFace P.hF_pos P.hpq P.Ap_nonneg P.hEdgeSym P.hQ_psd θ'

/-- Cyclic second-variation decoupling directly on `StationaryUnitPrism 6` (`n = 6`, `ρ = 1`). -/
theorem cyclic_J_n6 (P : StationaryUnitPrism 6) (θ' : Fin 6 → ℝ) :
    0 ≤ ∑ i : Fin 6, P.F i * (P.normFace i).J_rho 1 (θ' i) :=
  cyclic_second_variation_nonneg_even (by omega) (by decide) P.F P.signedFace P.hF_pos P.hpq
    P.Ap_nonneg P.hEdgeSym P.hQ_psd θ'

end StationaryUnitPrism

/-! ### Part 6: Exact Regular `n`-Gonal Prism Volume Comparator (`n ≥ 7`) -/

private theorem sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      linarith
    have hsin : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith)
    have hsin_abs : |Real.sin (t / 2)| ≤ t / 2 := by
      have := Real.abs_sin_le_abs (x := t / 2)
      rwa [abs_of_nonneg (by linarith : 0 ≤ t / 2)] at this
    have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2))]; nlinarith [abs_nonneg (Real.sin (t / 2))]
    linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
    intro t ht
    let f : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
    have hderiv : ∀ u : ℝ, HasDerivAt f (Real.cos u - (1 - u ^ 2 / 2)) u := by
      intro u
      have h : HasDerivAt f (Real.cos u - (1 - (3 : ℕ) * u ^ (3 - 1) / 6)) u :=
        (Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))
      convert h using 1; norm_num; ring
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun u _ => (hderiv u).continuousAt.continuousWithinAt
      · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        rw [(hderiv u).deriv]; linarith [h1 u hu0]
    have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    simp only [f, Real.sin_zero] at h0; linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    let f : ℝ → ℝ := fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u
    have hderiv : ∀ u : ℝ, HasDerivAt f (Real.sin u - (u - u ^ 3 / 6)) u := by
      intro u
      have h : HasDerivAt f (0 - (2 : ℕ) * u ^ (2 - 1) / 2 + (4 : ℕ) * u ^ (4 - 1) / 24 - -Real.sin u) u :=
        (((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
      convert h using 1; norm_num; ring
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun u _ => (hderiv u).continuousAt.continuousWithinAt
      · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        rw [(hderiv u).deriv]; linarith [h2 u hu0]
    have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    simp only [f, Real.cos_zero] at h0; linarith
  let f : ℝ → ℝ := fun u => u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u
  have hderiv : ∀ u : ℝ, HasDerivAt f (1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u) u := by
    intro u
    have h : HasDerivAt f (1 - (3 : ℕ) * u ^ (3 - 1) / 6 + (5 : ℕ) * u ^ (5 - 1) / 120 - Real.cos u) u :=
      (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)
    convert h using 1; norm_num; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u _ => (hderiv u).continuousAt.continuousWithinAt
    · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
      rw [(hderiv u).deriv]; linarith [h3 u hu0]
  have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
  simp only [f, Real.sin_zero] at h0; linarith

/-- Monotonicity of `tan x / x` on `(0, π / 2)` (proved from `sin(2 x) ≤ 2 x`). -/
theorem tan_div_self_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi / 2) :
    Real.tan a / a ≤ Real.tan b / b := by
  let f : ℝ → ℝ := fun x => Real.tan x / x
  have hcos_pos : ∀ x ∈ Set.Icc a b, 0 < Real.cos x := fun x hx =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt f ((x - Real.sin x * Real.cos x) / (x ^ 2 * Real.cos x ^ 2)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hc_ne : Real.cos x ≠ 0 := ne_of_gt (hcos_pos x hx)
    have h1 : HasDerivAt f ((1 / Real.cos x ^ 2 * x - Real.tan x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_tan hc_ne).div (hasDerivAt_id x) (ne_of_gt hx_pos)
    have heq : (1 / Real.cos x ^ 2 * x - Real.tan x * 1) / x ^ 2 =
        (x - Real.sin x * Real.cos x) / (x ^ 2 * Real.cos x ^ 2) := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hc_ne, ne_of_gt hx_pos]
    rwa [heq] at h1
  have hmono : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx_mem := interior_subset hx
      rw [(hderiv x hx_mem).deriv]
      have hx_pos : 0 < x := lt_of_lt_of_le ha hx_mem.1
      have hnum : 0 ≤ x - Real.sin x * Real.cos x := by
        have h2 := Real.sin_le (by linarith : 0 ≤ 2 * x)
        rw [Real.sin_two_mul] at h2
        linarith
      exact div_nonneg hnum (by positivity)
  exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-- Exact regular upright `n`-gonal prism volume bound: for ALL `n ≥ 7`,
`V_reg(n) = 2 n tan(π / n) < 4 √3`! -/
theorem regular_prism_volume_lt_four_sqrt3 {n : ℕ} (hn7 : 7 ≤ n) :
    2 * (n : ℝ) * Real.tan (Real.pi / (n : ℝ)) < 4 * Real.sqrt 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge7 : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
  have ha : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
  have hab : Real.pi / (n : ℝ) ≤ Real.pi / 7 :=
    div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hn_ge7
  have hb : Real.pi / 7 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hmono := tan_div_self_mono ha hab hb
  have hle : 2 * (n : ℝ) * Real.tan (Real.pi / (n : ℝ)) ≤ 14 * Real.tan (Real.pi / 7) := by
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 * Real.pi)
    have hl : 2 * Real.pi * (Real.tan (Real.pi / (n : ℝ)) / (Real.pi / (n : ℝ))) =
        2 * (n : ℝ) * Real.tan (Real.pi / (n : ℝ)) := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hn_pos]
    have hr : 2 * Real.pi * (Real.tan (Real.pi / 7) / (Real.pi / 7)) =
        14 * Real.tan (Real.pi / 7) := by
      field_simp [ne_of_gt Real.pi_pos]; ring
    linarith
  -- Bound `tan(π / 7) < 2 √3 / 7`:
  let x : ℝ := Real.pi / 7
  have hx0 : 0 < x := div_pos Real.pi_pos (by norm_num)
  have hx_lt : x < 4488 / 10000 := by
    dsimp only [x]; linarith [Real.pi_lt_d4]
  have hsin_le : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := sin_le_poly5 (le_of_lt hx0)
  have hsin_ub : Real.sin x < 434 / 1000 := by
    have hpoly : x - x ^ 3 / 6 + x ^ 5 / 120 < 434 / 1000 := by
      -- On `0 < x < 0.4488`, `x - x³/6 + x⁵/120` is strictly increasing (derivative `1 - x²/2 + x⁴/24 > 0`)!
      have hdiff : (4488 / 10000 : ℝ) - (4488 / 10000) ^ 3 / 6 + (4488 / 10000) ^ 5 / 120 -
          (x - x ^ 3 / 6 + x ^ 5 / 120) =
          (4488 / 10000 - x) *
            (1 - ((4488 / 10000) ^ 2 + (4488 / 10000) * x + x ^ 2) / 6 +
              ((4488 / 10000) ^ 4 + (4488 / 10000) ^ 3 * x + (4488 / 10000) ^ 2 * x ^ 2 +
                (4488 / 10000) * x ^ 3 + x ^ 4) / 120) := by ring
      have hfac_pos : 0 < 1 - ((4488 / 10000 : ℝ) ^ 2 + (4488 / 10000) * x + x ^ 2) / 6 +
          ((4488 / 10000) ^ 4 + (4488 / 10000) ^ 3 * x + (4488 / 10000) ^ 2 * x ^ 2 +
            (4488 / 10000) * x ^ 3 + x ^ 4) / 120 := by
        have h1 : (4488 / 10000 : ℝ) ^ 2 + (4488 / 10000) * x + x ^ 2 < 1 := by nlinarith
        have h2 : 0 ≤ (4488 / 10000 : ℝ) ^ 4 + (4488 / 10000) ^ 3 * x + (4488 / 10000) ^ 2 * x ^ 2 +
            (4488 / 10000) * x ^ 3 + x ^ 4 := by positivity
        linarith
      have hnum : (4488 / 10000 : ℝ) - (4488 / 10000) ^ 3 / 6 + (4488 / 10000) ^ 5 / 120 < 434 / 1000 := by
        norm_num
      nlinarith
    linarith
  have hcos_lb : 899 / 1000 < Real.cos x := by
    have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (x / 2)
      linarith
    have hsin_abs : |Real.sin (x / 2)| ≤ x / 2 := by
      have := Real.abs_sin_le_abs (x := x / 2)
      rwa [abs_of_nonneg (by linarith : 0 ≤ x / 2)] at this
    have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (x / 2))]; nlinarith [abs_nonneg (Real.sin (x / 2))]
    nlinarith
  have hcos_pos : 0 < Real.cos x := by linarith
  have htan_lt : Real.tan x < 434 / 899 := by
    rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos_pos]
    have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hx0) (by dsimp only [x]; linarith [Real.pi_pos])
    nlinarith
  have h14 : 14 * Real.tan x < 4 * Real.sqrt 3 := by
    have hnum : (14 * (434 / 899 : ℝ)) ^ 2 < (4 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  linarith

end

end SteinitzPrism
