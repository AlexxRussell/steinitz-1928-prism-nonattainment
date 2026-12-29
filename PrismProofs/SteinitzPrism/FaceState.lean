module

public import PrismProofs.SteinitzPrism.FaceAlgebra
public import PrismProofs.SteinitzPrism.SimplexBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Canonical Side-Face State & Local Inequality Interface (Steinitz 1928, ALL n ≥ 6)

Defines the unified `FaceVars` and `FaceFeasible` structure shared by:
  - Region B (`KernelStrip.lean`: exact-dyadic small-`r` strip verifier),
  - Region A (`KernelBernstein.lean`: zero-calculus 2D Bernstein Degree-6 SOS verifier),
  - `PrismGeometry.lean` (deriving `FaceFeasible` from any convex `n`-gonal prism with unit insphere),
  - `MomentReduction.lean` (closing the global contradiction for all `n ≥ 6`).
-/

namespace SteinitzPrism

noncomputable section

/-- Normalized geometric coordinates of one side face of a unit-tangent convex `n`-gonal prism. -/
structure FaceVars where
  p : ℝ
  r : ℝ
  u : ℝ
  w : ℝ
  v : ℝ
  B : ℝ

namespace FaceVars

def q (f : FaceVars) : ℝ := (1 - f.p) * f.r
def g (f : FaceVars) : ℝ := (1 - f.p) * f.r / (1 + f.p)
def j (f : FaceVars) : ℝ := f.g * f.r
def a (f : FaceVars) : ℝ := a_q f.p f.q
def A (f : FaceVars) : ℝ := A_q f.p f.q
def gp (f : FaceVars) : ℝ := 1 - f.p / 3 + f.q * f.g / 3
def gm (f : FaceVars) : ℝ := 1 + f.p / 3 + f.q * f.r / 3

/-- Homogenized coordinates `h = 1/(1 + w)`, `W = w/(1 + w)`, `U = u/(1 + w)`, `vs = v/(1 + w)`
satisfying `W + h = 1`, `W = h w`, `U = h u`, `vs = h v`. -/
def h (f : FaceVars) : ℝ := 1 / (1 + f.w)
def W (f : FaceVars) : ℝ := f.w / (1 + f.w)
def U (f : FaceVars) : ℝ := f.u / (1 + f.w)
def vs (f : FaceVars) : ℝ := f.v / (1 + f.w)

def wp (f : FaceVars) : ℝ := f.w + f.g ^ 2 * f.u - 2 * f.g * f.v
def wm (f : FaceVars) : ℝ := f.w + f.r ^ 2 * f.u + 2 * f.r * f.v
def c (f : FaceVars) : ℝ := -f.w + f.j * f.u + (f.g - f.r) * f.v

def dp (f : FaceVars) : ℝ := 2 * f.gp ^ 2 / (f.gp ^ 2 + f.wp)
def dm (f : FaceVars) : ℝ := 2 * f.gm ^ 2 / (f.gm ^ 2 + f.wm)
def X (f : FaceVars) : ℝ := 1 - (f.dp + f.dm) / 2
def Z (f : FaceVars) : ℝ := (f.dm - f.dp) / 2
def kp (f : FaceVars) : ℝ := f.dp / f.gp
def km (f : FaceVars) : ℝ := f.dm / f.gm
def k (f : FaceVars) : ℝ := (f.kp + f.km) / 2
def m (f : FaceVars) : ℝ := (f.km - f.kp) / 2

def H (f : FaceVars) : ℝ := Real.sqrt (f.u * f.w - f.v ^ 2)

-- Exact edge-flux quadratics
def Nsp (f : FaceVars) : ℝ := (1 + f.q) ^ 2 * f.u + f.p ^ 2 * f.w - 2 * f.p * (1 + f.q) * f.v
def Nsm (f : FaceVars) : ℝ := (1 - f.q) ^ 2 * f.u + f.p ^ 2 * f.w + 2 * f.p * (1 - f.q) * f.v
def Ntp (f : FaceVars) : ℝ := (1 + f.p) ^ 2 * f.w + f.q ^ 2 * f.u - 2 * f.q * (1 + f.p) * f.v
def Ntm (f : FaceVars) : ℝ := (1 - f.p) ^ 2 * f.w + f.q ^ 2 * f.u + 2 * f.q * (1 - f.p) * f.v

-- Exact side-face second-variation quadratics `Qtt, Qss, T0, Cstar`
def Mt (f : FaceVars) : ℝ :=
  (f.Nsp / bp f.p f.q * ((1 + f.q) ^ 2 / 3 + f.p ^ 2 / 9) +
   f.Nsm / bm f.p f.q * ((1 - f.q) ^ 2 / 3 + f.p ^ 2 / 9) +
   f.Ntp / ap f.p f.q * ((1 - f.p / 3) ^ 2 + f.q ^ 2 / 3) +
   f.Ntm / am f.p f.q * ((-1 - f.p / 3) ^ 2 + f.q ^ 2 / 3)) / 4

def Ms (f : FaceVars) : ℝ :=
  (f.Nsp / bp f.p f.q * ((1 - f.q / 3) ^ 2 + f.p ^ 2 / 3) +
   f.Nsm / bm f.p f.q * ((-1 - f.q / 3) ^ 2 + f.p ^ 2 / 3) +
   f.Ntp / ap f.p f.q * ((1 + f.p) ^ 2 / 3 + f.q ^ 2 / 9) +
   f.Ntm / am f.p f.q * ((1 - f.p) ^ 2 / 3 + f.q ^ 2 / 9)) / 4

def Qtt (f : FaceVars) : ℝ := f.w + 2 * ((1 + f.q ^ 2) / 3 - f.p ^ 2 / 9) - f.Mt
def Qss (f : FaceVars) : ℝ := f.u + 2 * ((1 + f.p ^ 2) / 3 - f.q ^ 2 / 9) - f.Ms

def L0 (f : FaceVars) : ℝ :=
  (f.Nsp / bp f.p f.q + f.Nsm / bm f.p f.q + f.Ntp / ap f.p f.q + f.Ntm / am f.p f.q) / 4

def T0 (f : FaceVars) : ℝ := 6 * f.v + 8 * f.p * f.q / 3 * (1 - f.L0)

def Ap (f : FaceVars) : ℝ := bp f.p f.q + f.Nsp / bp f.p f.q
def Am (f : FaceVars) : ℝ := bm f.p f.q + f.Nsm / bm f.p f.q
def M0 (f : FaceVars) : ℝ := (f.Ap + f.Am) / 2
def D0 (f : FaceVars) : ℝ := (f.Ap - f.Am) / 2
def Cstar (f : FaceVars) : ℝ := muM_q f.p f.q * f.M0 + 2 * f.q * f.D0

/-- Parametric second-variation energy `J_ρ(θ)` for face-local shear amplitude `θ : ℝ`. -/
def dc (f : FaceVars) (ρ : ℝ) : ℝ :=
  2 * f.T0 - ρ * (4 * f.p * f.D0 + 4 * f.p * f.q / 3 * f.M0)

def lc (f : FaceVars) (ρ : ℝ) : ℝ :=
  ρ * f.q * ((50 * f.p + 30) * f.M0 - 10 * f.q * f.D0) / 11

def e0 (f : FaceVars) (ρ : ℝ) : ℝ :=
  6 * f.Qss + ρ * (
    (3 + f.q ^ 2 / 3 - f.p ^ 2 + ((5 * f.p + 3) ^ 2 + f.q ^ 2) / 11) * f.M0 -
    f.q * (2 + (10 * f.p + 6) / 11) * f.D0)

def J_rho (f : FaceVars) (ρ θ : ℝ) : ℝ :=
  (1 + f.p ^ 2 / 3) / 12 * ((6 * f.Qtt - ρ * f.Cstar) + θ * f.dc ρ + |θ| * f.lc ρ + θ ^ 2 * f.e0 ρ)

-- Moment invariants (using exact degree-2 upper bound `I3ub`)
def I1 (f : FaceVars) : ℝ := f.X + f.B * f.a / 2
def I2 (f : FaceVars) : ℝ := f.X ^ 2 - f.B * f.A + f.B ^ 2 * f.a / 2
def I3ub (f : FaceVars) : ℝ := f.Z ^ 2 + f.B - f.X ^ 2 + (f.q ^ 2 - f.p ^ 2) / 9 - f.B * f.a / 2
def Ic (f : FaceVars) : ℝ := f.a * (f.k - 1 + f.B) + 2 * f.p * f.m / 3

/-- Target local RHS for `n ≥ 7` (`λ = 23/10`, constant multipliers). -/
def RHS_n7 (f : FaceVars) : ℝ :=
  (23 / 10 : ℝ) * f.A + (5 / 2 : ℝ) * f.I1 + (19 / 4 : ℝ) * f.I2 +
  (-1 / 2 : ℝ) * f.I3ub + (7 / 6 : ℝ) * f.Ic

/-- Target local RHS for `n = 6` (`λ = 401/200`, double-zero-drift multipliers). -/
def RHS_n6 (f : FaceVars) : ℝ :=
  (401 / 200 : ℝ) * f.A + (29 / 18 + 4 * f.B) * f.I1 + (2 : ℝ) * f.I2 +
  (-2 / 3 : ℝ) * f.I3ub + (1 / 9 + 4 * f.B) * f.Ic

/-- Complete geometric feasibility predicate for a side face of a unit-tangent prism with `V ≤ 4√3` (or `V ≤ q20Volume`). -/
structure Feasible (f : FaceVars) : Prop where
  hp0 : 0 ≤ f.p
  hp1 : f.p < 1
  hr0 : 0 ≤ f.r
  hr1 : f.r < 1
  hu : 0 ≤ f.u
  hw : 0 ≤ f.w
  hdet16 : 16 / 27 ≤ f.u * f.w - f.v ^ 2
  hdet57 : (5 * f.a / 7) ^ 2 ≤ f.u * f.w - f.v ^ 2
  hQtt : 0 ≤ f.Qtt
  hQss : 0 ≤ f.Qss
  hPR : f.T0 ^ 2 ≤ 36 * f.Qtt * f.Qss
  hB0 : 0 ≤ f.B
  hB_le : f.B ≤ 4 / 9
  hB_eq : f.B = f.X + f.kp * f.km * (f.gp * f.gm + f.c) / 2
  hunit : f.X ^ 2 + f.B * f.Z ^ 2 / (1 - f.B) ≤ f.B
  hkp3 : f.kp * (1 + f.g) ≤ 3 * (1 - f.B)
  hkm3 : f.km * (1 + f.r) ≤ 3 * (1 - f.B)

theorem Feasible.hq0 {f : FaceVars} (hf : f.Feasible) : 0 ≤ f.q :=
  mul_nonneg (by linarith [hf.hp1]) hf.hr0

theorem Feasible.hpq_lt {f : FaceVars} (hf : f.Feasible) : f.p + f.q < 1 := by
  unfold q
  have h1 : 0 < 1 - f.p := by linarith [hf.hp1]
  have h2 : (1 - f.p) * f.r < 1 - f.p := by nlinarith [hf.hr1]
  linarith

theorem Feasible.huw_pos {f : FaceVars} (hf : f.Feasible) : 0 < f.u * f.w := by
  nlinarith [hf.hdet16, sq_nonneg f.v]

theorem Feasible.hu_pos {f : FaceVars} (hf : f.Feasible) : 0 < f.u := by
  by_contra h
  have hu0 : f.u = 0 := le_antisymm (le_of_not_gt h) hf.hu
  have := hf.huw_pos
  rw [hu0, zero_mul] at this
  linarith

theorem Feasible.hw_pos {f : FaceVars} (hf : f.Feasible) : 0 < f.w := by
  by_contra h
  have hw0 : f.w = 0 := le_antisymm (le_of_not_gt h) hf.hw
  have := hf.huw_pos
  rw [hw0, mul_zero] at this
  linarith

theorem Feasible.h_pos {f : FaceVars} (hf : f.Feasible) : 0 < f.h := by
  unfold h; have := hf.hw_pos; positivity

theorem Feasible.gp_pos {f : FaceVars} (hf : f.Feasible) : 0 < f.gp := by
  unfold gp g q
  have h1 : 0 < 1 + f.p := by linarith [hf.hp0]
  have h2 : 0 ≤ (1 - f.p) * f.r * ((1 - f.p) * f.r / (1 + f.p)) := by
    have : 0 ≤ (1 - f.p) * f.r := mul_nonneg (by linarith [hf.hp1]) hf.hr0
    exact mul_nonneg this (div_nonneg this (le_of_lt h1))
  linarith [hf.hp1]

theorem Feasible.gm_pos {f : FaceVars} (hf : f.Feasible) : 0 < f.gm := by
  unfold gm q
  have h1 : 0 ≤ (1 - f.p) * f.r * f.r :=
    mul_nonneg (mul_nonneg (by linarith [hf.hp1]) hf.hr0) hf.hr0
  linarith [hf.hp0]

theorem Feasible.wp_nonneg {f : FaceVars} (hf : f.Feasible) : 0 ≤ f.wp := by
  unfold wp
  have hw := hf.hw_pos
  have hmul : f.w * (f.w + f.g ^ 2 * f.u - 2 * f.g * f.v) =
      (f.w - f.g * f.v) ^ 2 + f.g ^ 2 * (f.u * f.w - f.v ^ 2) := by ring
  have hnn : 0 ≤ (f.w - f.g * f.v) ^ 2 + f.g ^ 2 * (f.u * f.w - f.v ^ 2) := by
    nlinarith [sq_nonneg (f.w - f.g * f.v), sq_nonneg f.g, hf.hdet16]
  nlinarith

theorem Feasible.wm_nonneg {f : FaceVars} (hf : f.Feasible) : 0 ≤ f.wm := by
  unfold wm
  have hw := hf.hw_pos
  have hmul : f.w * (f.w + f.r ^ 2 * f.u + 2 * f.r * f.v) =
      (f.w + f.r * f.v) ^ 2 + f.r ^ 2 * (f.u * f.w - f.v ^ 2) := by ring
  have hnn : 0 ≤ (f.w + f.r * f.v) ^ 2 + f.r ^ 2 * (f.u * f.w - f.v ^ 2) := by
    nlinarith [sq_nonneg (f.w + f.r * f.v), sq_nonneg f.r, hf.hdet16]
  nlinarith

/-- Exact linearity of `Mt` in `(u, w, v)` via `SimplexBounds.{Mu, Mw, Mv}`. -/
theorem Mt_eq_lin (f : FaceVars) :
    f.Mt = Mu f.p f.q * f.u + Mw f.p f.q * f.w + Mv f.p f.q * f.v := by
  unfold Mt Nsp Nsm Ntp Ntm Mu Mw Mv
  ring

/-- Exact `(p, q) ↔ (q, p), (u, w) ↔ (w, u)` duality of `Ms` and `Mt`! -/
theorem Ms_eq_lin (f : FaceVars) :
    f.Ms = Mu f.q f.p * f.w + Mw f.q f.p * f.u + Mv f.q f.p * f.v := by
  have hab : bp f.q f.p = ap f.p f.q ∧ bm f.q f.p = am f.p f.q ∧
      ap f.q f.p = bp f.p f.q ∧ am f.q f.p = bm f.p f.q := by
    unfold ap am bp bm a_q
    refine ⟨by ring, by ring, by ring, by ring⟩
  unfold Ms Nsp Nsm Ntp Ntm Mu Mw Mv
  rw [hab.1, hab.2.1, hab.2.2.1, hab.2.2.2]
  ring

/-- Exact linearity of `J_rho f 1 0` in `(1, u, w, v)` via `SimplexBounds.{J1_h, J1_u, J1_w, J1_v}`! -/
theorem J1_eq_lin (f : FaceVars) :
    f.J_rho 1 0 = J1_h f.p f.q + J1_u f.p f.q * f.u + J1_w f.p f.q * f.w + J1_v f.p f.q * f.v := by
  have hMt := Mt_eq_lin f
  unfold J_rho Qtt Cstar M0 D0 Ap Am Nsp Nsm J1_h J1_u J1_w J1_v Cs_h Cs_u Cs_w Cs_v
  rw [hMt]
  simp only [zero_mul, abs_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  ring

/-- Consequent exact feasibility inequality `R ≥ 0` in homogenized coordinates `(h, W, U, vs)`! -/
theorem Feasible.R_nonneg {f : FaceVars} (hf : f.Feasible) :
    0 ≤ 4 - f.W + 4 * f.h * (f.q ^ 2 - f.p ^ 2 / 3) + 6 * f.p * f.q * max f.vs 0 -
      (1 + 6 * f.q ^ 2) * f.U := by
  have hMu := Mu_ge hf.hp0 hf.hq0 hf.hpq_lt
  have hMw := Mw_ge hf.hp0 hf.hq0 hf.hpq_lt
  have hMv0 := Mv_le_zero hf.hp0 hf.hq0 hf.hpq_lt
  have hMv1 := Mv_ge_neg_pq hf.hp0 hf.hq0 hf.hpq_lt
  have hQtt := hf.hQtt
  unfold Qtt at hQtt
  rw [Mt_eq_lin] at hQtt
  have hv_le : -6 * Mv f.p f.q * f.v ≤ 6 * f.p * f.q * max f.v 0 := by
    rcases le_total 0 f.v with hv | hv
    · rw [max_eq_left hv]; nlinarith
    · rw [max_eq_right hv]; nlinarith
  have h1 : 0 ≤ 4 + 3 * f.w + 4 * (f.q ^ 2 - f.p ^ 2 / 3) + 6 * f.p * f.q * max f.v 0 -
      (1 + 6 * f.q ^ 2) * f.u := by
    nlinarith [hf.hu, hf.hw]
  have h1w : 0 < 1 + f.w := by linarith [hf.hw_pos]
  have hmax : max f.vs 0 = max f.v 0 / (1 + f.w) := by
    unfold vs
    rcases le_total 0 f.v with hv | hv
    · rw [max_eq_left hv, max_eq_left (div_nonneg hv (le_of_lt h1w))]
    · rw [max_eq_right hv, max_eq_right (div_nonpos_of_nonpos_of_nonneg hv (le_of_lt h1w)), zero_div]
  have hscale : 4 - f.W + 4 * f.h * (f.q ^ 2 - f.p ^ 2 / 3) + 6 * f.p * f.q * max f.vs 0 -
      (1 + 6 * f.q ^ 2) * f.U =
      (4 + 3 * f.w + 4 * (f.q ^ 2 - f.p ^ 2 / 3) + 6 * f.p * f.q * max f.v 0 -
      (1 + 6 * f.q ^ 2) * f.u) / (1 + f.w) := by
    rw [hmax]
    unfold W h U
    field_simp [ne_of_gt h1w]
    ring
  rw [hscale]
  exact div_nonneg h1 (le_of_lt h1w)

/-- Consequent exact feasibility inequality `P ≥ 0` in homogenized coordinates `(h, W, U, vs)`
(by `(p, q) ↔ (q, p)` duality from `SimplexBounds`)! -/
theorem Feasible.P_nonneg {f : FaceVars} (hf : f.Feasible) :
    0 ≤ 4 * f.h * (1 + f.p ^ 2 - f.q ^ 2 / 3) + 3 * f.U + 6 * f.p * f.q * max f.vs 0 -
      (1 + 6 * f.p ^ 2) * f.W := by
  have hqp : f.q + f.p < 1 := by linarith [hf.hpq_lt]
  have hMu := Mu_ge hf.hq0 hf.hp0 hqp
  have hMw := Mw_ge hf.hq0 hf.hp0 hqp
  have hMv0 := Mv_le_zero hf.hq0 hf.hp0 hqp
  have hMv1 := Mv_ge_neg_pq hf.hq0 hf.hp0 hqp
  have hQss := hf.hQss
  unfold Qss at hQss
  rw [Ms_eq_lin] at hQss
  have hv_le : -6 * Mv f.q f.p * f.v ≤ 6 * f.p * f.q * max f.v 0 := by
    rcases le_total 0 f.v with hv | hv
    · rw [max_eq_left hv]; nlinarith
    · rw [max_eq_right hv]; nlinarith
  have h1 : 0 ≤ 4 * (1 + f.p ^ 2 - f.q ^ 2 / 3) + 3 * f.u + 6 * f.p * f.q * max f.v 0 -
      (1 + 6 * f.p ^ 2) * f.w := by
    nlinarith [hf.hu, hf.hw]
  have h1w : 0 < 1 + f.w := by linarith [hf.hw_pos]
  have hmax : max f.vs 0 = max f.v 0 / (1 + f.w) := by
    unfold vs
    rcases le_total 0 f.v with hv | hv
    · rw [max_eq_left hv, max_eq_left (div_nonneg hv (le_of_lt h1w))]
    · rw [max_eq_right hv, max_eq_right (div_nonpos_of_nonpos_of_nonneg hv (le_of_lt h1w)), zero_div]
  have hscale : 4 * f.h * (1 + f.p ^ 2 - f.q ^ 2 / 3) + 3 * f.U + 6 * f.p * f.q * max f.vs 0 -
      (1 + 6 * f.p ^ 2) * f.W =
      (4 * (1 + f.p ^ 2 - f.q ^ 2 / 3) + 3 * f.u + 6 * f.p * f.q * max f.v 0 -
      (1 + 6 * f.p ^ 2) * f.w) / (1 + f.w) := by
    rw [hmax]
    unfold W h U
    field_simp [ne_of_gt h1w]
  rw [hscale]
  exact div_nonneg h1 (le_of_lt h1w)

/-- Secondary AM-GM square-root bound `H / √3 ≤ u/6 + w/2 - v²/(6w)` (used in `n = 6` strip Test 4). -/
theorem H_div_sqrt3_le_amgm_v {u w v : ℝ} (hw : 0 < w) (hdet : 0 ≤ u * w - v ^ 2) :
    Real.sqrt (u * w - v ^ 2) / Real.sqrt 3 ≤ u / 6 + w / 2 - v ^ 2 / (6 * w) := by
  have hwne : w ≠ 0 := ne_of_gt hw
  have hrhs_nn : 0 ≤ u / 6 + w / 2 - v ^ 2 / (6 * w) := by
    have h1 : 0 ≤ (u * w - v ^ 2) + 3 * w ^ 2 := by nlinarith
    have h2 : u / 6 + w / 2 - v ^ 2 / (6 * w) = ((u * w - v ^ 2) + 3 * w ^ 2) / (6 * w) := by
      field_simp [hwne]; ring
    rw [h2]
    exact div_nonneg h1 (by positivity)
  have hlhs_nn : 0 ≤ Real.sqrt (u * w - v ^ 2) / Real.sqrt 3 :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (Real.sqrt (u * w - v ^ 2) / Real.sqrt 3) ^ 2 ≤ (u / 6 + w / 2 - v ^ 2 / (6 * w)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hdet, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hdiff : (u / 6 + w / 2 - v ^ 2 / (6 * w)) ^ 2 - (u * w - v ^ 2) / 3 =
        ((u * w - v ^ 2 - 3 * w ^ 2) / (6 * w)) ^ 2 := by
      field_simp [hwne]; ring
    have hnn : 0 ≤ ((u * w - v ^ 2 - 3 * w ^ 2) / (6 * w)) ^ 2 := sq_nonneg _
    linarith
  nlinarith

/-- Root-box a priori enclosure on any small-`r` strip `r ≤ 1/16`: `U ≤ 9`, `|vs| ≤ 3`, `du ∈ [-3, 9]`. -/
theorem Feasible.strip_root_bounds {f : FaceVars} (hf : f.Feasible) (hr16 : f.r ≤ 1 / 16) :
    f.W + f.h = 1 ∧ 0 ≤ f.W ∧ f.W ≤ 1 ∧ 0 < f.h ∧ f.h ≤ 1 ∧
    0 ≤ f.U ∧ f.U ≤ 9 ∧ -3 ≤ f.vs ∧ f.vs ≤ 3 ∧
    -1 ≤ f.W - f.h * (1 - f.p ^ 2 / 9) ∧ f.W - f.h * (1 - f.p ^ 2 / 9) ≤ 1 ∧
    -3 ≤ f.U - 3 * f.W ∧ f.U - 3 * f.W ≤ 9 := by
  have hw0 := hf.hw_pos
  have h1w : 0 < 1 + f.w := by linarith
  have hWh : f.W + f.h = 1 := by unfold W h; field_simp [ne_of_gt h1w]; ring
  have hW0 : 0 ≤ f.W := div_nonneg (le_of_lt hw0) (le_of_lt h1w)
  have hh0 : 0 < f.h := hf.h_pos
  have hW1 : f.W ≤ 1 := by linarith
  have hh1 : f.h ≤ 1 := by linarith
  have hU0 : 0 ≤ f.U := div_nonneg hf.hu (le_of_lt h1w)
  have hvsq : f.vs ^ 2 ≤ f.U * f.W := by
    unfold vs U W
    have h1 : f.v ^ 2 ≤ f.u * f.w := by linarith [hf.hdet16]
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have hq_le : f.q ≤ 1 / 16 := by unfold q; nlinarith [hf.hp0, hf.hp1, hf.hr0]
  have hR := hf.R_nonneg
  have hvs_le_U : f.vs ^ 2 ≤ f.U := by nlinarith
  have hmax_le : max f.vs 0 ≤ f.U / 6 + 3 / 2 := by
    rcases le_total 0 f.vs with hv | hv
    · rw [max_eq_left hv]; nlinarith [sq_nonneg (f.vs - 3)]
    · rw [max_eq_right hv]; linarith
  have hpq_le : f.p * f.q ≤ 1 / 16 := by nlinarith [hf.hp0, hf.hp1, hf.hq0]
  have hU9 : f.U ≤ 9 := by
    have hq2 : f.q ^ 2 ≤ 1 / 256 := by nlinarith [hf.hq0]
    have h1 : 6 * f.p * f.q * max f.vs 0 ≤ 6 * (1 / 16) * (f.U / 6 + 3 / 2) := by
      have hmax0 : 0 ≤ max f.vs 0 := le_max_right _ _
      nlinarith
    nlinarith [sq_nonneg f.p, sq_nonneg f.q]
  have hvs3 : -3 ≤ f.vs ∧ f.vs ≤ 3 := by
    have : f.vs ^ 2 ≤ 9 := by linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hp2 : 0 ≤ f.p ^ 2 ∧ f.p ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [hf.hp0, hf.hp1]⟩
  have hw0_bounds : 8 / 9 ≤ 1 - f.p ^ 2 / 9 ∧ 1 - f.p ^ 2 / 9 ≤ 1 := ⟨by linarith, by linarith⟩
  refine ⟨hWh, hW0, hW1, hh0, hh1, hU0, hU9, hvs3.1, hvs3.2,
    by nlinarith, by nlinarith, by linarith, by linarith⟩

end FaceVars

end

end SteinitzPrism
