module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact Simplex-Positive Polynomial Bounds for Bilinear Quadrilateral Second Variation

Uses an exact dense integer bivariate polynomial kernel (`Poly2`) with simplex homogenization
`p = x / (1 + x + y), q = y / (1 + x + y)` so every degree-6..14 positivity bound on the open
simplex `{p ≥ 0, q ≥ 0, p + q < 1}` is proved in milliseconds by pure kernel `rfl`.
-/

namespace SteinitzPrism

section PolyKernel

abbrev Poly1 := List Int
abbrev Poly2 := List Poly1

def eval1 : Poly1 → ℝ → ℝ
  | [], _ => 0
  | c :: cs, y => (c : ℝ) + y * eval1 cs y

def Poly1.add : Poly1 → Poly1 → Poly1
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: Poly1.add p q

def Poly1.scale (k : Int) : Poly1 → Poly1
  | [] => []
  | a :: p => (k * a) :: Poly1.scale k p

def Poly1.mul : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: p, q => Poly1.add (Poly1.scale a q) (0 :: Poly1.mul p q)

def Poly1.allNonneg : Poly1 → Bool
  | [] => true
  | a :: p => decide (0 ≤ a) && Poly1.allNonneg p

def deg1Le : Nat → Poly1 → Bool
  | _, [] => true
  | _, [_] => true
  | 0, _ :: _ :: _ => false
  | d + 1, _ :: cs => deg1Le d cs

theorem eval1_add (p q : Poly1) (y : ℝ) :
    eval1 (Poly1.add p q) y = eval1 p y + eval1 q y := by
  induction p generalizing q with
  | nil => simp [Poly1.add, eval1]
  | cons a p ih =>
    cases q with
    | nil => simp [Poly1.add, eval1]
    | cons b q => simp [Poly1.add, eval1, ih]; ring

theorem eval1_scale (k : Int) (p : Poly1) (y : ℝ) :
    eval1 (Poly1.scale k p) y = (k : ℝ) * eval1 p y := by
  induction p with
  | nil => simp [Poly1.scale, eval1]
  | cons a p ih => simp [Poly1.scale, eval1, ih]; ring

theorem eval1_mul (p q : Poly1) (y : ℝ) :
    eval1 (Poly1.mul p q) y = eval1 p y * eval1 q y := by
  induction p with
  | nil => simp [Poly1.mul, eval1]
  | cons a p ih => simp [Poly1.mul, eval1, eval1_add, eval1_scale, ih]; ring

theorem eval1_nonneg {p : Poly1} {y : ℝ} (hy : 0 ≤ y) (h : Poly1.allNonneg p = true) :
    0 ≤ eval1 p y := by
  induction p with
  | nil => simp [eval1]
  | cons a p ih =>
    simp only [Poly1.allNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h.1
    have hp := ih h.2
    simp only [eval1]
    nlinarith

def eval2 : Poly2 → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | r :: rs, x, y => eval1 r y + x * eval2 rs x y

def Poly2.add : Poly2 → Poly2 → Poly2
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => Poly1.add a b :: Poly2.add p q

def Poly2.scale (k : Int) : Poly2 → Poly2
  | [] => []
  | r :: rs => Poly1.scale k r :: Poly2.scale k rs

def Poly2.sub (p q : Poly2) : Poly2 := Poly2.add p (Poly2.scale (-1) q)

def Poly2.scale1 (r : Poly1) : Poly2 → Poly2
  | [] => []
  | a :: p => Poly1.mul r a :: Poly2.scale1 r p

def Poly2.mul : Poly2 → Poly2 → Poly2
  | [], _ => []
  | r :: rs, q => Poly2.add (Poly2.scale1 r q) ([] :: Poly2.mul rs q)

def Poly2.mulX (p : Poly2) : Poly2 := [] :: p

def Poly2.mulY : Poly2 → Poly2
  | [] => []
  | r :: rs => (0 :: r) :: Poly2.mulY rs

def Poly2.mulS (p : Poly2) : Poly2 := Poly2.add p (Poly2.add (Poly2.mulX p) (Poly2.mulY p))

def Poly2.powS : Nat → Poly2
  | 0 => [[1]]
  | n + 1 => Poly2.mulS (Poly2.powS n)

def Poly2.allNonneg : Poly2 → Bool
  | [] => true
  | r :: rs => Poly1.allNonneg r && Poly2.allNonneg rs

def deg2Le : Nat → Poly2 → Bool
  | _, [] => true
  | d, [r] => deg1Le d r
  | 0, _ :: _ :: _ => false
  | d + 1, r :: rs => deg1Le (d + 1) r && deg2Le d rs

def hom1 : Nat → Poly1 → Poly2
  | _, [] => []
  | d, [c] => if c == 0 then [] else Poly2.scale c (Poly2.powS d)
  | 0, _ :: _ :: _ => []
  | d + 1, c :: cs =>
    let tail := Poly2.mulY (hom1 d cs)
    if c == 0 then tail else Poly2.add (Poly2.scale c (Poly2.powS (d + 1))) tail

def hom2 : Nat → Poly2 → Poly2
  | _, [] => []
  | d, [r] => hom1 d r
  | 0, _ :: _ :: _ => []
  | d + 1, r :: rs => Poly2.add (hom1 (d + 1) r) (Poly2.mulX (hom2 d rs))

theorem eval2_add (p q : Poly2) (x y : ℝ) :
    eval2 (Poly2.add p q) x y = eval2 p x y + eval2 q x y := by
  induction p generalizing q with
  | nil => simp [Poly2.add, eval2]
  | cons a p ih =>
    cases q with
    | nil => simp [Poly2.add, eval2]
    | cons b q => simp [Poly2.add, eval2, eval1_add, ih]; ring

theorem eval2_scale (k : Int) (p : Poly2) (x y : ℝ) :
    eval2 (Poly2.scale k p) x y = (k : ℝ) * eval2 p x y := by
  induction p with
  | nil => simp [Poly2.scale, eval2]
  | cons r rs ih => simp [Poly2.scale, eval2, eval1_scale, ih]; ring

theorem eval2_sub (p q : Poly2) (x y : ℝ) :
    eval2 (Poly2.sub p q) x y = eval2 p x y - eval2 q x y := by
  unfold Poly2.sub
  rw [eval2_add, eval2_scale]
  push_cast
  ring

theorem eval2_scale1 (r : Poly1) (q : Poly2) (x y : ℝ) :
    eval2 (Poly2.scale1 r q) x y = eval1 r y * eval2 q x y := by
  induction q with
  | nil => simp [Poly2.scale1, eval2]
  | cons a qs ih => simp [Poly2.scale1, eval2, eval1_mul, ih]; ring

theorem eval2_mul (p q : Poly2) (x y : ℝ) :
    eval2 (Poly2.mul p q) x y = eval2 p x y * eval2 q x y := by
  induction p with
  | nil => simp [Poly2.mul, eval2]
  | cons r rs ih => simp [Poly2.mul, eval2, eval1, eval2_add, eval2_scale1, ih]; ring

theorem eval2_mulX (p : Poly2) (x y : ℝ) :
    eval2 (Poly2.mulX p) x y = x * eval2 p x y := by
  simp [Poly2.mulX, eval2, eval1]

theorem eval2_mulY (p : Poly2) (x y : ℝ) :
    eval2 (Poly2.mulY p) x y = y * eval2 p x y := by
  induction p with
  | nil => simp [Poly2.mulY, eval2]
  | cons r rs ih => simp [Poly2.mulY, eval2, eval1, ih]; ring

theorem eval2_mulS (p : Poly2) (x y : ℝ) :
    eval2 (Poly2.mulS p) x y = (1 + x + y) * eval2 p x y := by
  simp [Poly2.mulS, eval2_add, eval2_mulX, eval2_mulY]; ring

theorem eval2_powS (n : Nat) (x y : ℝ) :
    eval2 (Poly2.powS n) x y = (1 + x + y) ^ n := by
  induction n with
  | zero => simp [Poly2.powS, eval2, eval1]
  | succ n ih => simp [Poly2.powS, eval2_mulS, ih, pow_succ]; ring

theorem eval2_nonneg {p : Poly2} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Poly2.allNonneg p = true) : 0 ≤ eval2 p x y := by
  induction p with
  | nil => simp [eval2]
  | cons r rs ih =>
    simp only [Poly2.allNonneg, Bool.and_eq_true] at h
    have hr := eval1_nonneg hy h.1
    have hrs := ih h.2
    simp only [eval2]
    nlinarith

theorem eval2_hom1 (d : Nat) (r : Poly1) (x y : ℝ) (hs : 1 + x + y ≠ 0)
    (hd : deg1Le d r = true) :
    eval2 (hom1 d r) x y = eval1 r (y / (1 + x + y)) * (1 + x + y) ^ d := by
  induction r generalizing d with
  | nil => simp [hom1, eval2, eval1]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [hom1, eval1, mul_zero, add_zero]
      split_ifs with hc
      · have hc0 : c = 0 := beq_iff_eq.mp hc
        subst hc0; simp [eval2]
      · rw [eval2_scale, eval2_powS]
    | cons c2 cs2 =>
      cases d with
      | zero => simp [deg1Le] at hd
      | succ d' =>
        simp only [deg1Le] at hd
        have iht := ih d' hd
        simp only [hom1]
        split_ifs with hc
        · have hc0 : c = 0 := beq_iff_eq.mp hc
          subst hc0
          rw [eval2_mulY, iht]
          simp only [eval1, Int.cast_zero, zero_add]
          field_simp [hs]; ring
        · rw [eval2_add, eval2_scale, eval2_powS, eval2_mulY, iht]
          simp only [eval1]
          field_simp [hs]; ring

theorem eval2_hom2 (d : Nat) (p : Poly2) (x y : ℝ) (hs : 1 + x + y ≠ 0)
    (hd : deg2Le d p = true) :
    eval2 (hom2 d p) x y = eval2 p (x / (1 + x + y)) (y / (1 + x + y)) * (1 + x + y) ^ d := by
  induction p generalizing d with
  | nil => simp [hom2, eval2]
  | cons r rs ih =>
    cases rs with
    | nil =>
      simp only [deg2Le] at hd
      simp only [hom2, eval2, mul_zero, add_zero]
      exact eval2_hom1 d r x y hs hd
    | cons r2 rs2 =>
      cases d with
      | zero => simp [deg2Le] at hd
      | succ d' =>
        simp only [deg2Le, Bool.and_eq_true] at hd
        have h1 := eval2_hom1 (d' + 1) r x y hs hd.1
        have h2 := ih d' hd.2
        simp only [hom2, eval2, eval2_add, eval2_mulX, h1, h2]
        field_simp [hs]; ring

private theorem simplex_coords {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ p = x / (1 + x + y) ∧ q = y / (1 + x + y) := by
  have hd : 0 < 1 - p - q := by linarith
  refine ⟨p / (1 - p - q), q / (1 - p - q), div_nonneg hp (le_of_lt hd),
    div_nonneg hq (le_of_lt hd), ?_, ?_⟩ <;> (field_simp [ne_of_gt hd]; ring)

/-- Universal simplex positivity certificate: if `P` has total degree `≤ d` and its simplex
homogenization `hom2 d P` has all nonnegative integer coefficients, then `eval2 P p q ≥ 0`
on the entire open simplex `{p ≥ 0, q ≥ 0, p + q < 1}`. -/
theorem poly2_simplex_nonneg (P : Poly2) (d : Nat)
    (hd : deg2Le d P = true) (hnn : Poly2.allNonneg (hom2 d P) = true)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1) :
    0 ≤ eval2 P p q := by
  obtain ⟨x, y, hx, hy, hp_eq, hq_eq⟩ := simplex_coords hp hq hpq
  have hs_pos : 0 < 1 + x + y := by linarith
  have hsd_pos : 0 < (1 + x + y) ^ d := pow_pos hs_pos d
  have hhom := eval2_hom2 d P x y (ne_of_gt hs_pos) hd
  have hge : 0 ≤ eval2 (hom2 d P) x y := eval2_nonneg hx hy hnn
  rw [hp_eq, hq_eq]
  have hprod : 0 ≤ eval2 P (x / (1 + x + y)) (y / (1 + x + y)) * (1 + x + y) ^ d := by
    linarith
  exact nonneg_of_mul_nonneg_left hprod hsd_pos

end PolyKernel

noncomputable section

def a_q (p q : ℝ) : ℝ := 1 - (p ^ 2 - q ^ 2) / 3
def A_q (p q : ℝ) : ℝ := (2 + a_q p q) / 6
def bp (p q : ℝ) : ℝ := 1 + (p ^ 2 - q ^ 2) / 3 + 2 * q / 3
def bm (p q : ℝ) : ℝ := 1 + (p ^ 2 - q ^ 2) / 3 - 2 * q / 3
def ap (p q : ℝ) : ℝ := a_q p q + 2 * p / 3
def am (p q : ℝ) : ℝ := a_q p q - 2 * p / 3

def Mu (p q : ℝ) : ℝ :=
  ((1 + q) ^ 2 / bp p q * ((1 + q) ^ 2 / 3 + p ^ 2 / 9) +
   (1 - q) ^ 2 / bm p q * ((1 - q) ^ 2 / 3 + p ^ 2 / 9) +
   q ^ 2 / ap p q * ((1 - p / 3) ^ 2 + q ^ 2 / 3) +
   q ^ 2 / am p q * ((-1 - p / 3) ^ 2 + q ^ 2 / 3)) / 4

def Mw (p q : ℝ) : ℝ :=
  (p ^ 2 / bp p q * ((1 + q) ^ 2 / 3 + p ^ 2 / 9) +
   p ^ 2 / bm p q * ((1 - q) ^ 2 / 3 + p ^ 2 / 9) +
   (1 + p) ^ 2 / ap p q * ((1 - p / 3) ^ 2 + q ^ 2 / 3) +
   (1 - p) ^ 2 / am p q * ((-1 - p / 3) ^ 2 + q ^ 2 / 3)) / 4

def Mv (p q : ℝ) : ℝ :=
  (-2 * p * (1 + q) / bp p q * ((1 + q) ^ 2 / 3 + p ^ 2 / 9) +
    2 * p * (1 - q) / bm p q * ((1 - q) ^ 2 / 3 + p ^ 2 / 9) -
    2 * q * (1 + p) / ap p q * ((1 - p / 3) ^ 2 + q ^ 2 / 3) +
    2 * q * (1 - p) / am p q * ((-1 - p / 3) ^ 2 + q ^ 2 / 3)) / 4

def muM_q (p q : ℝ) : ℝ := 1 - 14 * q ^ 2 / 11 - p ^ 2 / 3
def Cs_h (p q : ℝ) : ℝ := muM_q p q * (bp p q + bm p q) / 2 + q * (bp p q - bm p q)
def Cs_u (p q : ℝ) : ℝ := muM_q p q * ((1 + q) ^ 2 / bp p q + (1 - q) ^ 2 / bm p q) / 2 + q * ((1 + q) ^ 2 / bp p q - (1 - q) ^ 2 / bm p q)
def Cs_w (p q : ℝ) : ℝ := muM_q p q * (p ^ 2 / bp p q + p ^ 2 / bm p q) / 2 + q * (p ^ 2 / bp p q - p ^ 2 / bm p q)
def Cs_v (p q : ℝ) : ℝ := muM_q p q * (-2 * p * (1 + q) / bp p q + 2 * p * (1 - q) / bm p q) / 2 + q * (-2 * p * (1 + q) / bp p q - 2 * p * (1 - q) / bm p q)

def J1_h (p q : ℝ) : ℝ := (1 + p ^ 2 / 3) / 12 * (12 * ((1 + q ^ 2) / 3 - p ^ 2 / 9) - Cs_h p q)
def J1_u (p q : ℝ) : ℝ := (1 + p ^ 2 / 3) / 12 * (-6 * Mu p q - Cs_u p q)
def J1_w (p q : ℝ) : ℝ := (1 + p ^ 2 / 3) / 12 * (6 * (1 - Mw p q) - Cs_w p q)
def J1_v (p q : ℝ) : ℝ := (1 + p ^ 2 / 3) / 12 * (-6 * Mv p q - Cs_v p q)

def K_p (p : ℝ) : ℝ := (27 + p ^ 4) / 36
def Eh (p q : ℝ) : ℝ := q ^ 2 * (49 / 200 + 31 * p ^ 2 / 200 - 7 * q ^ 2 / 200)
def Eu (p q : ℝ) : ℝ := -37 * q ^ 2 / 50 - 21 * p ^ 2 * (q ^ 2 / (1 - p ^ 2)) / 50
def Ew (p q : ℝ) : ℝ := 2 * p * q ^ 2 / 25
def Ev_neg (p q : ℝ) : ℝ := 61 * p * q / 100
def Ev_pos (p q : ℝ) : ℝ := p * q * (61 / 100 + 3 / 200 + q / 4)

theorem simplex_denoms_pos {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1) :
    0 < ap p q ∧ 0 < am p q ∧ 0 < bp p q ∧ 0 < bm p q ∧ 0 < 1 - p ^ 2 := by
  have hp1 : p < 1 := by linarith
  have hq1 : q < 1 := by linarith
  unfold ap am bp bm a_q
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

-- Exact integer `Poly2` building blocks in `(p, q)`.
private def p_ap3 : Poly2 := [[3, 0, 1], [2], [-1]]
private def p_am3 : Poly2 := [[3, 0, 1], [-2], [-1]]
private def p_bp3 : Poly2 := [[3, 2, -1], [], [1]]
private def p_bm3 : Poly2 := [[3, -2, -1], [], [1]]
private def p_omp2 : Poly2 := [[1], [], [-1]]
private def p_Qp9 : Poly2 := [[3, 6, 3], [], [1]]
private def p_Qm9 : Poly2 := [[3, -6, 3], [], [1]]
private def p_Rp9 : Poly2 := [[9, 0, 3], [-6], [1]]
private def p_Rm9 : Poly2 := [[9, 0, 3], [6], [1]]
private def p_muM33 : Poly2 := [[33, 0, -42], [], [-11]]
private def p_3pp2 : Poly2 := [[3], [], [1]]
private def p_Kp36 : Poly2 := [[27], [], [], [], [1]]
private def p_op : Poly2 := [[1], [1]]
private def p_om : Poly2 := [[1], [-1]]
private def p_oq : Poly2 := [[1, 1]]
private def p_omq : Poly2 := [[1, -1]]
private def p_p : Poly2 := [[], [1]]
private def p_q : Poly2 := [[0, 1]]
private def p_p2 : Poly2 := [[], [], [1]]
private def p_q2 : Poly2 := [[0, 0, 1]]
private def p_op2 : Poly2 := Poly2.mul p_op p_op
private def p_om2 : Poly2 := Poly2.mul p_om p_om
private def p_oq2 : Poly2 := Poly2.mul p_oq p_oq
private def p_omq2 : Poly2 := Poly2.mul p_omq p_omq
private def p_apam : Poly2 := Poly2.mul p_ap3 p_am3
private def p_bpbm : Poly2 := Poly2.mul p_bp3 p_bm3
private def p_D4 : Poly2 := Poly2.mul p_apam p_bpbm

private theorem eval_blocks (p q : ℝ) :
    eval2 p_ap3 p q = 3 * ap p q ∧
    eval2 p_am3 p q = 3 * am p q ∧
    eval2 p_bp3 p q = 3 * bp p q ∧
    eval2 p_bm3 p q = 3 * bm p q ∧
    eval2 p_omp2 p q = 1 - p ^ 2 ∧
    eval2 p_Qp9 p q = 9 * ((1 + q) ^ 2 / 3 + p ^ 2 / 9) ∧
    eval2 p_Qm9 p q = 9 * ((1 - q) ^ 2 / 3 + p ^ 2 / 9) ∧
    eval2 p_Rp9 p q = 9 * ((1 - p / 3) ^ 2 + q ^ 2 / 3) ∧
    eval2 p_Rm9 p q = 9 * ((-1 - p / 3) ^ 2 + q ^ 2 / 3) ∧
    eval2 p_muM33 p q = 33 * muM_q p q ∧
    eval2 p_3pp2 p q = 3 + p ^ 2 ∧
    eval2 p_Kp36 p q = 36 * K_p p := by
  unfold p_ap3 p_am3 p_bp3 p_bm3 p_omp2 p_Qp9 p_Qm9 p_Rp9 p_Rm9 p_muM33 p_3pp2 p_Kp36
  unfold ap am bp bm a_q muM_q K_p
  simp only [eval2, eval1, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring,
          by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem eval_small (p q : ℝ) :
    eval2 p_op p q = 1 + p ∧
    eval2 p_om p q = 1 - p ∧
    eval2 p_oq p q = 1 + q ∧
    eval2 p_omq p q = 1 - q ∧
    eval2 p_p p q = p ∧
    eval2 p_q p q = q ∧
    eval2 p_p2 p q = p ^ 2 ∧
    eval2 p_q2 p q = q ^ 2 ∧
    eval2 p_op2 p q = (1 + p) ^ 2 ∧
    eval2 p_om2 p q = (1 - p) ^ 2 ∧
    eval2 p_oq2 p q = (1 + q) ^ 2 ∧
    eval2 p_omq2 p q = (1 - q) ^ 2 ∧
    eval2 p_apam p q = 9 * ap p q * am p q ∧
    eval2 p_bpbm p q = 9 * bp p q * bm p q ∧
    eval2 p_D4 p q = 81 * ap p q * am p q * bp p q * bm p q := by
  have hb := eval_blocks p q
  unfold p_D4
  unfold p_op2 p_om2 p_oq2 p_omq2 p_apam p_bpbm
  simp only [eval2_mul, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1]
  unfold p_op p_om p_oq p_omq p_p p_q p_p2 p_q2
  simp only [eval2, eval1, Int.cast_neg, Int.cast_one, Int.cast_zero]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
          by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

-- Numerators `36 * {Mu, Mw, Mv} * D4` (exact integer `Poly2`).
private def p_Mu36 : Poly2 :=
  Poly2.scale 3 (
    Poly2.add
      (Poly2.add
        (Poly2.mul (Poly2.mul p_oq2 p_Qp9) (Poly2.mul p_apam p_bm3))
        (Poly2.mul (Poly2.mul p_omq2 p_Qm9) (Poly2.mul p_apam p_bp3)))
      (Poly2.add
        (Poly2.mul (Poly2.mul p_q2 p_Rp9) (Poly2.mul p_am3 p_bpbm))
        (Poly2.mul (Poly2.mul p_q2 p_Rm9) (Poly2.mul p_ap3 p_bpbm))))

private def p_Mw36 : Poly2 :=
  Poly2.scale 3 (
    Poly2.add
      (Poly2.add
        (Poly2.mul (Poly2.mul p_p2 p_Qp9) (Poly2.mul p_apam p_bm3))
        (Poly2.mul (Poly2.mul p_p2 p_Qm9) (Poly2.mul p_apam p_bp3)))
      (Poly2.add
        (Poly2.mul (Poly2.mul p_op2 p_Rp9) (Poly2.mul p_am3 p_bpbm))
        (Poly2.mul (Poly2.mul p_om2 p_Rm9) (Poly2.mul p_ap3 p_bpbm))))

private def p_Mv36 : Poly2 :=
  Poly2.scale 3 (
    Poly2.add
      (Poly2.add
        (Poly2.scale (-2) (Poly2.mul (Poly2.mul (Poly2.mul p_p p_oq) p_Qp9) (Poly2.mul p_apam p_bm3)))
        (Poly2.scale 2 (Poly2.mul (Poly2.mul (Poly2.mul p_p p_omq) p_Qm9) (Poly2.mul p_apam p_bp3))))
      (Poly2.add
        (Poly2.scale (-2) (Poly2.mul (Poly2.mul (Poly2.mul p_q p_op) p_Rp9) (Poly2.mul p_am3 p_bpbm)))
        (Poly2.scale 2 (Poly2.mul (Poly2.mul (Poly2.mul p_q p_om) p_Rm9) (Poly2.mul p_ap3 p_bpbm)))))

-- Numerators `66 * {Cs_u, Cs_w, Cs_v} * D4` (exact integer `Poly2`).
private def p_Csu66 : Poly2 :=
  Poly2.scale 3 (Poly2.mul p_apam (
    Poly2.add
      (Poly2.mul p_muM33 (Poly2.add (Poly2.mul p_oq2 p_bm3) (Poly2.mul p_omq2 p_bp3)))
      (Poly2.scale 66 (Poly2.mul p_q (Poly2.sub (Poly2.mul p_oq2 p_bm3) (Poly2.mul p_omq2 p_bp3))))))

private def p_Csw66 : Poly2 :=
  Poly2.scale 3 (Poly2.mul p_apam (
    Poly2.add
      (Poly2.mul p_muM33 (Poly2.add (Poly2.mul p_p2 p_bm3) (Poly2.mul p_p2 p_bp3)))
      (Poly2.scale 66 (Poly2.mul p_q (Poly2.sub (Poly2.mul p_p2 p_bm3) (Poly2.mul p_p2 p_bp3))))))

private def p_Csv66 : Poly2 :=
  Poly2.scale 3 (Poly2.mul p_apam (
    Poly2.add
      (Poly2.mul p_muM33 (Poly2.add
        (Poly2.scale (-2) (Poly2.mul (Poly2.mul p_p p_oq) p_bm3))
        (Poly2.scale 2 (Poly2.mul (Poly2.mul p_p p_omq) p_bp3))))
      (Poly2.scale 66 (Poly2.mul p_q (Poly2.sub
        (Poly2.scale (-2) (Poly2.mul (Poly2.mul p_p p_oq) p_bm3))
        (Poly2.scale 2 (Poly2.mul (Poly2.mul p_p p_omq) p_bp3)))))))

-- Numerators `2376 * {J1_u, J1_w, J1_v} * D4` (since `2376 = 36 * 66`).
private def p_J1u2376 : Poly2 :=
  Poly2.mul p_3pp2 (Poly2.sub (Poly2.scale (-11) p_Mu36) p_Csu66)

private def p_J1w2376 : Poly2 :=
  Poly2.mul p_3pp2 (Poly2.sub (Poly2.scale 11 (Poly2.sub (Poly2.scale 36 p_D4) p_Mw36)) p_Csw66)

private def p_J1v2376 : Poly2 :=
  Poly2.mul p_3pp2 (Poly2.sub (Poly2.scale (-11) p_Mv36) p_Csv66)

private theorem eval_M_nums {p q : ℝ} (hap : ap p q ≠ 0) (ham : am p q ≠ 0)
    (hbp : bp p q ≠ 0) (hbm : bm p q ≠ 0) :
    eval2 p_Mu36 p q = 36 * Mu p q * (81 * ap p q * am p q * bp p q * bm p q) ∧
    eval2 p_Mw36 p q = 36 * Mw p q * (81 * ap p q * am p q * bp p q * bm p q) ∧
    eval2 p_Mv36 p q = 36 * Mv p q * (81 * ap p q * am p q * bp p q * bm p q) := by
  have hb := eval_blocks p q
  have hs := eval_small p q
  refine ⟨?_, ?_, ?_⟩
  · unfold p_Mu36 Mu
    simp only [eval2_scale, eval2_add, eval2_mul, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1,
      hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    field_simp [hap, ham, hbp, hbm]; ring
  · unfold p_Mw36 Mw
    simp only [eval2_scale, eval2_add, eval2_mul, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1,
      hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    field_simp [hap, ham, hbp, hbm]; ring
  · unfold p_Mv36 Mv
    simp only [eval2_scale, eval2_add, eval2_mul, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1,
      hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
      hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    field_simp [hap, ham, hbp, hbm]; ring

private theorem eval_Cs_nums {p q : ℝ} (hbp : bp p q ≠ 0) (hbm : bm p q ≠ 0) :
    eval2 p_Csu66 p q = 66 * Cs_u p q * (81 * ap p q * am p q * bp p q * bm p q) ∧
    eval2 p_Csw66 p q = 66 * Cs_w p q * (81 * ap p q * am p q * bp p q * bm p q) ∧
    eval2 p_Csv66 p q = 66 * Cs_v p q * (81 * ap p q * am p q * bp p q * bm p q) := by
  have hb := eval_blocks p q
  have hs := eval_small p q
  refine ⟨?_, ?_, ?_⟩
  · unfold p_Csu66 Cs_u
    simp only [eval2_scale, eval2_add, eval2_sub, eval2_mul, hb.2.2.1, hb.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1]
    field_simp [hbp, hbm]; ring
  · unfold p_Csw66 Cs_w
    simp only [eval2_scale, eval2_add, eval2_sub, eval2_mul, hb.2.2.1, hb.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.1]
    field_simp [hbp, hbm]; ring
  · unfold p_Csv66 Cs_v
    simp only [eval2_scale, eval2_add, eval2_sub, eval2_mul, hb.2.2.1, hb.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.1]
    field_simp [hbp, hbm]; ring

private theorem eval_J1_nums {p q : ℝ} (hap : ap p q ≠ 0) (ham : am p q ≠ 0)
    (hbp : bp p q ≠ 0) (hbm : bm p q ≠ 0) :
    eval2 p_J1u2376 p q = 2376 * J1_u p q * (81 * ap p q * am p q * bp p q * bm p q) ∧
    eval2 p_J1w2376 p q = 2376 * J1_w p q * (81 * ap p q * am p q * bp p q * bm p q) ∧
    eval2 p_J1v2376 p q = 2376 * J1_v p q * (81 * ap p q * am p q * bp p q * bm p q) := by
  have hb := eval_blocks p q
  have hs := eval_small p q
  have hm := eval_M_nums hap ham hbp hbm
  have hc := eval_Cs_nums hbp hbm
  refine ⟨?_, ?_, ?_⟩
  · unfold p_J1u2376 J1_u
    simp only [eval2_mul, eval2_sub, eval2_scale, hb.2.2.2.2.2.2.2.2.2.2.1, hm.1, hc.1]
    ring
  · unfold p_J1w2376 J1_w
    simp only [eval2_mul, eval2_sub, eval2_scale, hb.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hm.2.1, hc.2.1]
    ring
  · unfold p_J1v2376 J1_v
    simp only [eval2_mul, eval2_sub, eval2_scale, hb.2.2.2.2.2.2.2.2.2.2.1, hm.2.2, hc.2.2]
    ring

-- The 9 exact integer `Poly2` certificates.
private def cert_Mu_ge : Poly2 :=
  Poly2.sub (Poly2.scale 3 p_Mu36) (Poly2.mul [[18, 0, 108]] p_D4)

private def cert_Mw_ge : Poly2 :=
  Poly2.sub (Poly2.scale 3 p_Mw36) (Poly2.scale 54 p_D4)

private def cert_Mv_le0 : Poly2 :=
  Poly2.scale (-3) p_Mv36

private def cert_Mv_ge : Poly2 :=
  Poly2.add (Poly2.scale 3 p_Mv36) (Poly2.scale 108 (Poly2.mul (Poly2.mul p_p p_q) p_D4))

private def p_Csh198 : Poly2 :=
  Poly2.add
    (Poly2.mul p_muM33 (Poly2.add p_bp3 p_bm3))
    (Poly2.scale 66 (Poly2.mul p_q (Poly2.sub p_bp3 p_bm3)))

private def p_J1h7128 : Poly2 :=
  Poly2.mul p_3pp2 (Poly2.sub (Poly2.scale 66 [[12, 0, 12], [], [-4]]) p_Csh198)

private def cert_Eh : Poly2 :=
  Poly2.sub
    (Poly2.scale 891 (Poly2.mul p_q2 [[49, 0, -7], [], [31]]))
    (Poly2.add
      (Poly2.sub (Poly2.scale 25 p_J1h7128) (Poly2.scale 19800 [[9, 0, 1], [], [-1]]))
      (Poly2.scale 550 (Poly2.mul p_Kp36 [[9], [], [-1]])))

private def cert_Eu : Poly2 :=
  Poly2.sub
    (Poly2.scale 1188 (Poly2.mul p_q2 (Poly2.mul (Poly2.sub (Poly2.scale (-37) p_omp2) (Poly2.scale 21 p_p2)) p_D4)))
    (Poly2.mul p_omp2 (Poly2.add (Poly2.scale 25 p_J1u2376) (Poly2.scale 9900 p_D4)))

private def cert_Ew : Poly2 :=
  Poly2.sub
    (Poly2.scale 4752 (Poly2.mul (Poly2.mul p_p p_q2) p_D4))
    (Poly2.sub
      (Poly2.add (Poly2.scale 25 p_J1w2376) (Poly2.scale 29700 p_D4))
      (Poly2.scale 1650 (Poly2.mul p_Kp36 p_D4)))

private def cert_Ev_neg : Poly2 :=
  Poly2.sub
    (Poly2.scale 25 p_J1v2376)
    (Poly2.scale 36234 (Poly2.mul (Poly2.mul p_p p_q) p_D4))

private def cert_Ev_pos : Poly2 :=
  Poly2.sub
    (Poly2.scale 7425 (Poly2.mul (Poly2.mul p_p p_q) (Poly2.mul [[5, 2]] p_D4)))
    (Poly2.scale 25 p_J1v2376)

-- All 9 simplex positivity certificates verified by kernel `rfl`!
private theorem cert_Mu_ge_ok :
    deg2Le 10 cert_Mu_ge = true ∧ Poly2.allNonneg (hom2 10 cert_Mu_ge) = true := ⟨rfl, rfl⟩
private theorem cert_Mw_ge_ok :
    deg2Le 10 cert_Mw_ge = true ∧ Poly2.allNonneg (hom2 10 cert_Mw_ge) = true := ⟨rfl, rfl⟩
private theorem cert_Mv_le0_ok :
    deg2Le 10 cert_Mv_le0 = true ∧ Poly2.allNonneg (hom2 10 cert_Mv_le0) = true := ⟨rfl, rfl⟩
private theorem cert_Mv_ge_ok :
    deg2Le 10 cert_Mv_ge = true ∧ Poly2.allNonneg (hom2 10 cert_Mv_ge) = true := ⟨rfl, rfl⟩
private theorem cert_Eh_ok :
    deg2Le 6 cert_Eh = true ∧ Poly2.allNonneg (hom2 6 cert_Eh) = true := ⟨rfl, rfl⟩
private theorem cert_Eu_ok :
    deg2Le 14 cert_Eu = true ∧ Poly2.allNonneg (hom2 14 cert_Eu) = true := ⟨rfl, rfl⟩
private theorem cert_Ew_ok :
    deg2Le 12 cert_Ew = true ∧ Poly2.allNonneg (hom2 12 cert_Ew) = true := ⟨rfl, rfl⟩
private theorem cert_Ev_neg_ok :
    deg2Le 12 cert_Ev_neg = true ∧ Poly2.allNonneg (hom2 12 cert_Ev_neg) = true := ⟨rfl, rfl⟩
private theorem cert_Ev_pos_ok :
    deg2Le 12 cert_Ev_pos = true ∧ Poly2.allNonneg (hom2 12 cert_Ev_pos) = true := ⟨rfl, rfl⟩

theorem Mu_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1) :
    0 ≤ Mu p q - (1 / 6 + q ^ 2) := by
  obtain ⟨hap, ham, hbp, hbm, _⟩ := simplex_denoms_pos hp hq hpq
  have hm := eval_M_nums (ne_of_gt hap) (ne_of_gt ham) (ne_of_gt hbp) (ne_of_gt hbm)
  have hs := eval_small p q
  have hnn := poly2_simplex_nonneg cert_Mu_ge 10 cert_Mu_ge_ok.1 cert_Mu_ge_ok.2 hp hq hpq
  have hev : eval2 cert_Mu_ge p q = 108 * (Mu p q - (1 / 6 + q ^ 2)) * (81 * ap p q * am p q * bp p q * bm p q) := by
    unfold cert_Mu_ge
    simp only [eval2_sub, eval2_scale, eval2_mul, hm.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      eval2, eval1, Int.cast_ofNat, Int.cast_zero]
    ring
  have hd : 0 < 108 * (81 * ap p q * am p q * bp p q * bm p q) := by positivity
  have h1 : 0 ≤ (Mu p q - (1 / 6 + q ^ 2)) * (108 * (81 * ap p q * am p q * bp p q * bm p q)) := by linarith
  exact nonneg_of_mul_nonneg_left h1 hd

theorem Mw_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1) :
    0 ≤ Mw p q - 1 / 2 := by
  obtain ⟨hap, ham, hbp, hbm, _⟩ := simplex_denoms_pos hp hq hpq
  have hm := eval_M_nums (ne_of_gt hap) (ne_of_gt ham) (ne_of_gt hbp) (ne_of_gt hbm)
  have hs := eval_small p q
  have hnn := poly2_simplex_nonneg cert_Mw_ge 10 cert_Mw_ge_ok.1 cert_Mw_ge_ok.2 hp hq hpq
  have hev : eval2 cert_Mw_ge p q = 108 * (Mw p q - 1 / 2) * (81 * ap p q * am p q * bp p q * bm p q) := by
    unfold cert_Mw_ge
    simp only [eval2_sub, eval2_scale, hm.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2, Int.cast_ofNat]
    ring
  have hd : 0 < 108 * (81 * ap p q * am p q * bp p q * bm p q) := by positivity
  have h1 : 0 ≤ (Mw p q - 1 / 2) * (108 * (81 * ap p q * am p q * bp p q * bm p q)) := by linarith
  exact nonneg_of_mul_nonneg_left h1 hd

theorem Mv_le_zero {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1) :
    0 ≤ -Mv p q := by
  obtain ⟨hap, ham, hbp, hbm, _⟩ := simplex_denoms_pos hp hq hpq
  have hm := eval_M_nums (ne_of_gt hap) (ne_of_gt ham) (ne_of_gt hbp) (ne_of_gt hbm)
  have hnn := poly2_simplex_nonneg cert_Mv_le0 10 cert_Mv_le0_ok.1 cert_Mv_le0_ok.2 hp hq hpq
  have hev : eval2 cert_Mv_le0 p q = 108 * (-Mv p q) * (81 * ap p q * am p q * bp p q * bm p q) := by
    unfold cert_Mv_le0
    simp only [eval2_scale, hm.2.2, Int.cast_neg, Int.cast_ofNat]
    ring
  have hd : 0 < 108 * (81 * ap p q * am p q * bp p q * bm p q) := by positivity
  have h1 : 0 ≤ (-Mv p q) * (108 * (81 * ap p q * am p q * bp p q * bm p q)) := by linarith
  exact nonneg_of_mul_nonneg_left h1 hd

theorem Mv_ge_neg_pq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1) :
    0 ≤ Mv p q + p * q := by
  obtain ⟨hap, ham, hbp, hbm, _⟩ := simplex_denoms_pos hp hq hpq
  have hm := eval_M_nums (ne_of_gt hap) (ne_of_gt ham) (ne_of_gt hbp) (ne_of_gt hbm)
  have hs := eval_small p q
  have hnn := poly2_simplex_nonneg cert_Mv_ge 10 cert_Mv_ge_ok.1 cert_Mv_ge_ok.2 hp hq hpq
  have hev : eval2 cert_Mv_ge p q = 108 * (Mv p q + p * q) * (81 * ap p q * am p q * bp p q * bm p q) := by
    unfold cert_Mv_ge
    simp only [eval2_add, eval2_scale, eval2_mul, hm.2.2, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2, Int.cast_ofNat]
    ring
  have hd : 0 < 108 * (81 * ap p q * am p q * bp p q * bm p q) := by positivity
  have h1 : 0 ≤ (Mv p q + p * q) * (108 * (81 * ap p q * am p q * bp p q * bm p q)) := by linarith
  exact nonneg_of_mul_nonneg_left h1 hd

theorem Eh_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1) :
    0 ≤ Eh p q - (J1_h p q - 2 * A_q p q + K_p p * (1 - p ^ 2 / 9)) := by
  have hb := eval_blocks p q
  have hs := eval_small p q
  have hnn := poly2_simplex_nonneg cert_Eh 6 cert_Eh_ok.1 cert_Eh_ok.2 hp hq hpq
  have hcs : eval2 p_Csh198 p q = 198 * Cs_h p q := by
    unfold p_Csh198 Cs_h
    simp only [eval2_add, eval2_sub, eval2_scale, eval2_mul, hb.2.2.1, hb.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.1, Int.cast_ofNat]
    ring
  have hj1 : eval2 p_J1h7128 p q = 7128 * J1_h p q := by
    unfold p_J1h7128 J1_h
    simp only [eval2_mul, eval2_sub, eval2_scale, hb.2.2.2.2.2.2.2.2.2.2.1, hcs,
      eval2, eval1, Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
    ring
  have hev : eval2 cert_Eh p q = 178200 * (Eh p q - (J1_h p q - 2 * A_q p q + K_p p * (1 - p ^ 2 / 9))) := by
    unfold cert_Eh Eh A_q a_q
    simp only [eval2_sub, eval2_add, eval2_scale, eval2_mul, hj1, hb.2.2.2.2.2.2.2.2.2.2.2,
      hs.2.2.2.2.2.2.2.1, eval2, eval1, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
    ring
  linarith

theorem Eu_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1) :
    0 ≤ Eu p q - (J1_u p q + 1 / 6) := by
  obtain ⟨hap, ham, hbp, hbm, h1mp2⟩ := simplex_denoms_pos hp hq hpq
  have hb := eval_blocks p q
  have hs := eval_small p q
  have hj := eval_J1_nums (ne_of_gt hap) (ne_of_gt ham) (ne_of_gt hbp) (ne_of_gt hbm)
  have hnn := poly2_simplex_nonneg cert_Eu 14 cert_Eu_ok.1 cert_Eu_ok.2 hp hq hpq
  have hev : eval2 cert_Eu p q = 59400 * (Eu p q - (J1_u p q + 1 / 6)) *
      ((1 - p ^ 2) * (81 * ap p q * am p q * bp p q * bm p q)) := by
    unfold cert_Eu Eu
    simp only [eval2_sub, eval2_add, eval2_scale, eval2_mul, hb.2.2.2.2.1,
      hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hj.1,
      Int.cast_ofNat, Int.cast_neg]
    field_simp [ne_of_gt h1mp2]; ring
  have hd : 0 < 59400 * ((1 - p ^ 2) * (81 * ap p q * am p q * bp p q * bm p q)) := by positivity
  have h1 : 0 ≤ (Eu p q - (J1_u p q + 1 / 6)) *
      (59400 * ((1 - p ^ 2) * (81 * ap p q * am p q * bp p q * bm p q))) := by linarith
  exact nonneg_of_mul_nonneg_left h1 hd

theorem Ew_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1) :
    0 ≤ Ew p q - (J1_w p q + 1 / 2 - K_p p) := by
  obtain ⟨hap, ham, hbp, hbm, _⟩ := simplex_denoms_pos hp hq hpq
  have hb := eval_blocks p q
  have hs := eval_small p q
  have hj := eval_J1_nums (ne_of_gt hap) (ne_of_gt ham) (ne_of_gt hbp) (ne_of_gt hbm)
  have hnn := poly2_simplex_nonneg cert_Ew 12 cert_Ew_ok.1 cert_Ew_ok.2 hp hq hpq
  have hev : eval2 cert_Ew p q = 59400 * (Ew p q - (J1_w p q + 1 / 2 - K_p p)) *
      (81 * ap p q * am p q * bp p q * bm p q) := by
    unfold cert_Ew Ew
    simp only [eval2_sub, eval2_add, eval2_scale, eval2_mul, hb.2.2.2.2.2.2.2.2.2.2.2,
      hs.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hj.2.1, Int.cast_ofNat]
    ring
  have hd : 0 < 59400 * (81 * ap p q * am p q * bp p q * bm p q) := by positivity
  have h1 : 0 ≤ (Ew p q - (J1_w p q + 1 / 2 - K_p p)) *
      (59400 * (81 * ap p q * am p q * bp p q * bm p q)) := by linarith
  exact nonneg_of_mul_nonneg_left h1 hd

theorem Ev_neg_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1) :
    0 ≤ J1_v p q - Ev_neg p q := by
  obtain ⟨hap, ham, hbp, hbm, _⟩ := simplex_denoms_pos hp hq hpq
  have hs := eval_small p q
  have hj := eval_J1_nums (ne_of_gt hap) (ne_of_gt ham) (ne_of_gt hbp) (ne_of_gt hbm)
  have hnn := poly2_simplex_nonneg cert_Ev_neg 12 cert_Ev_neg_ok.1 cert_Ev_neg_ok.2 hp hq hpq
  have hev : eval2 cert_Ev_neg p q = 59400 * (J1_v p q - Ev_neg p q) *
      (81 * ap p q * am p q * bp p q * bm p q) := by
    unfold cert_Ev_neg Ev_neg
    simp only [eval2_sub, eval2_scale, eval2_mul, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hj.2.2, Int.cast_ofNat]
    ring
  have hd : 0 < 59400 * (81 * ap p q * am p q * bp p q * bm p q) := by positivity
  have h1 : 0 ≤ (J1_v p q - Ev_neg p q) *
      (59400 * (81 * ap p q * am p q * bp p q * bm p q)) := by linarith
  exact nonneg_of_mul_nonneg_left h1 hd

theorem Ev_pos_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1) :
    0 ≤ Ev_pos p q - J1_v p q := by
  obtain ⟨hap, ham, hbp, hbm, _⟩ := simplex_denoms_pos hp hq hpq
  have hs := eval_small p q
  have hj := eval_J1_nums (ne_of_gt hap) (ne_of_gt ham) (ne_of_gt hbp) (ne_of_gt hbm)
  have hnn := poly2_simplex_nonneg cert_Ev_pos 12 cert_Ev_pos_ok.1 cert_Ev_pos_ok.2 hp hq hpq
  have hev : eval2 cert_Ev_pos p q = 59400 * (Ev_pos p q - J1_v p q) *
      (81 * ap p q * am p q * bp p q * bm p q) := by
    unfold cert_Ev_pos Ev_pos
    simp only [eval2_sub, eval2_scale, eval2_mul, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hj.2.2, eval2, eval1, Int.cast_ofNat]
    ring
  have hd : 0 < 59400 * (81 * ap p q * am p q * bp p q * bm p q) := by positivity
  have h1 : 0 ≤ (Ev_pos p q - J1_v p q) *
      (59400 * (81 * ap p q * am p q * bp p q * bm p q)) := by linarith
  exact nonneg_of_mul_nonneg_left h1 hd

/-- Combined exact `E` upper bound on the open simplex `p ≥ 0, q ≥ 0, p + q < 1`. -/
theorem J1_le_E_simplex {p q u w v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1)
    (hu : 0 ≤ u) (hw : 0 ≤ w) :
    (J1_h p q + J1_u p q * u + J1_w p q * w + J1_v p q * v) + u / 6 + w / 2 - 2 * A_q p q -
      K_p p * (w - (1 - p ^ 2 / 9)) ≤
    Eh p q + Eu p q * u + Ew p q * w +
      (p * q * (61 / 100 * v + (3 / 200 + q / 4) * max v 0)) := by
  have hh := Eh_bound hp hq hpq
  have h_u := Eu_bound hp hq hpq
  have h_w := Ew_bound hp hq hpq
  have h_vn := Ev_neg_bound hp hq hpq
  have h_vp := Ev_pos_bound hp hq hpq
  have hv_term : J1_v p q * v ≤ p * q * (61 / 100 * v + (3 / 200 + q / 4) * max v 0) := by
    rcases le_total 0 v with hv | hv
    · rw [max_eq_left hv]
      have h1 : J1_v p q ≤ Ev_pos p q := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hv
      unfold Ev_pos at h2
      linarith
    · rw [max_eq_right hv]
      have h1 : Ev_neg p q ≤ J1_v p q := by linarith
      have h2 := mul_le_mul_of_nonpos_right h1 hv
      unfold Ev_neg at h2
      linarith
  nlinarith

end

end SteinitzPrism
