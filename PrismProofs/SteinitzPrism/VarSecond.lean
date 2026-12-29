module

public import PrismProofs.SteinitzPrism.VariationRate
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! Narrowing the second-variation obligation to a finite algebraic identity:
the second derivative of the rational curve at `0` is `-|v|² N`, and the face
moments are differentiated through the Cramer-vertex derivatives. -/
namespace SteinitzPrism.Mesh
noncomputable section
open Finset Filter Topology

variable {n : ℕ}

/-- The explicit derivative of `bend N v` (raw product/quotient-rule form). -/
def bendD (N v : Vec3) (t : ℝ) : Vec3 :=
  (1 + t ^ 2 * dot3 v v / 4)⁻¹ •
      ((-(((2 : ℕ) : ℝ) * t ^ (2 - 1) * dot3 v v / 4)) • N + (1 : ℝ) • v) +
    (-(((2 : ℕ) : ℝ) * t ^ (2 - 1) * dot3 v v / 4) / (1 + t ^ 2 * dot3 v v / 4) ^ 2) •
      ((1 - t ^ 2 * dot3 v v / 4) • N + t • v)

theorem bend_hasDerivAt_D (N v : Vec3) (t : ℝ) : HasDerivAt (bend N v) (bendD N v t) t := by
  have hq := ((hasDerivAt_pow 2 t).mul_const (dot3 v v)).div_const 4
  have hc := (hq.const_add 1).inv (bend_den_pos v t).ne'
  have hw := ((hq.const_sub 1).smul_const N).add ((hasDerivAt_id t).smul_const v)
  exact hc.smul hw

theorem deriv_bend (N v : Vec3) : deriv (bend N v) = bendD N v :=
  funext fun t => (bend_hasDerivAt_D N v t).deriv

theorem bendD_zero (N v : Vec3) : bendD N v 0 = v := by
  simp [bendD]

theorem bendD_hasDerivAt (N v : Vec3) : HasDerivAt (bendD N v) (-(dot3 v v) • N) 0 := by
  have hq := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (dot3 v v)).div_const 4
  have hQ := (((hasDerivAt_pow (2 - 1) (0 : ℝ)).const_mul (((2 : ℕ) : ℝ))).mul_const
    (dot3 v v)).div_const 4
  have hC := (hq.const_add 1).inv (by norm_num)
  have hA := (hQ.neg.smul_const N).add_const ((1 : ℝ) • v)
  have hD := hQ.neg.div ((hq.const_add 1).pow 2) (by norm_num)
  have hB := ((hq.const_sub 1).smul_const N).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  refine HasDerivAt.congr_deriv (f := bendD N v) ((hC.smul hA).add (hD.smul hB)) ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> norm_num <;> ring

/-- Derivative of an oriented triangle moment. -/
def triMomD (N o a b N' o' a' b' : Vec3) : Vec3 :=
  ((det3 N' (a - o) (b - o) + det3 N (a' - o') (b - o) + det3 N (a - o) (b' - o')) / 2 / 3) •
      (o + a + b) +
    (det3 N (a - o) (b - o) / 2 / 3) • (o' + a' + b')

theorem hasDerivAt_triMom {N o a b : ℝ → Vec3} {N' o' a' b' : Vec3} {t0 : ℝ}
    (hN : HasDerivAt N N' t0) (hO : HasDerivAt o o' t0) (hA : HasDerivAt a a' t0)
    (hB : HasDerivAt b b' t0) :
    HasDerivAt (fun t => triMom (N t) (o t) (a t) (b t))
      (triMomD (N t0) (o t0) (a t0) (b t0) N' o' a' b') t0 := by
  have hd := ((hasDerivAt_det3 hN (hA.sub hO) (hB.sub hO)).div_const 2).div_const 3
  have hs := hd.smul ((hO.add hA).add hB)
  refine HasDerivAt.congr_deriv (f := fun t => triMom (N t) (o t) (a t) (b t)) hs ?_
  simp only [triMomD]
  try simp only [Pi.sub_apply]
  try simp only [Pi.add_apply]
  vnorm

def capMomD (P : Planes n) (v : Face n → Vec3) (xd : Bool → Fin n → Vec3) (s : Bool) : Vec3 :=
  (if s then (1 : ℝ) else -1) •
    ∑ i, triMomD (P.normal (cap s)) ((1 : ℝ) • P.normal (cap s)) (vertex P s i)
      (vertex P s (succ i)) (v (cap s)) ((1 : ℝ) • v (cap s)) (xd s i) (xd s (succ i))

def sideMomD (P : Planes n) (v : Face n → Vec3) (xd : Bool → Fin n → Vec3) (i : Fin n) : Vec3 :=
  triMomD (P.normal (side i)) (vertex P false (prev i)) (vertex P false i) (vertex P true i)
      (v (side i)) (xd false (prev i)) (xd false i) (xd true i) +
    triMomD (P.normal (side i)) (vertex P false (prev i)) (vertex P true i)
      (vertex P true (prev i)) (v (side i)) (xd false (prev i)) (xd true i) (xd true (prev i))

/-- Derivative of the face moments along the curve, through vertex derivatives `xd`. -/
def momD (P : Planes n) (v : Face n → Vec3) (xd : Bool → Fin n → Vec3) : Face n → Vec3
  | .inl s => capMomD P v xd s
  | .inr i => sideMomD P v xd i

theorem moment_hasDeriv (P : Planes n) (v : Face n → Vec3) (hT : Tangent P)
    (xd : Bool → Fin n → Vec3)
    (hxd : ∀ s i, HasDerivAt (fun t => vertex (curve P v t) s i) (xd s i) 0) (j : Face n) :
    HasDerivAt (fun t => moment (curve P v t) j) (momD P v xd j) 0 := by
  rcases j with s | i
  · have hO := (hasDerivAt_bend (P.normal (cap s)) (v (cap s))).const_smul (1 : ℝ)
    have hsum := HasDerivAt.sum (u := univ) (fun i _ => hasDerivAt_triMom
      (hasDerivAt_bend (P.normal (cap s)) (v (cap s))) hO (hxd s i) (hxd s (succ i)))
    have hsum' : HasDerivAt (fun t => ∑ i, triMom (bend (P.normal (cap s)) (v (cap s)) t)
        ((1 : ℝ) • bend (P.normal (cap s)) (v (cap s)) t) (vertex (curve P v t) s i)
        (vertex (curve P v t) s (succ i)))
        (∑ i, triMomD (bend (P.normal (cap s)) (v (cap s)) 0)
          ((1 : ℝ) • bend (P.normal (cap s)) (v (cap s)) 0) (vertex (curve P v 0) s i)
          (vertex (curve P v 0) s (succ i)) (v (cap s)) ((1 : ℝ) • v (cap s)) (xd s i)
          (xd s (succ i))) 0 := by
      refine hsum.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
      funext t
      rw [Finset.sum_apply]
      rfl
    have h := hsum'.const_smul (if s then (1 : ℝ) else -1)
    refine HasDerivAt.congr_deriv (f := fun t => moment (curve P v t) (cap s)) h ?_
    simp only [momD, capMomD, bend_zero, curve_zero P v hT]
  · have hS := hasDerivAt_bend (P.normal (side i)) (v (side i))
    have h := (hasDerivAt_triMom hS (hxd false (prev i)) (hxd false i) (hxd true i)).add
      (hasDerivAt_triMom hS (hxd false (prev i)) (hxd true i) (hxd true (prev i)))
    refine HasDerivAt.congr_deriv (f := fun t => moment (curve P v t) (side i)) h ?_
    simp only [momD, sideMomD, bend_zero, curve_zero P v hT]

theorem dot_smul_left (x w : Vec3) (k : ℝ) : dot3 (k • x) w = k * dot3 x w := by vnorm

/-- The derivative of the moment rate at `0`, for any tangent `v`. -/
theorem momentRate_hasDeriv (P : Planes n) (v : Face n → Vec3) (hT : Tangent P)
    (hP : OpenPrism P) :
    ∃ xd : Bool → Fin n → Vec3, VertexEqs P v xd ∧
      HasDerivAt (momentRate P v)
        (3 * ((∑ j, dot3 (v j) (v j) * area P j) - ∑ j, dot3 (v j) (momD P v xd j))) 0 := by
  choose xd hxd using vertex_hasDeriv P v hT hP
  refine ⟨xd, fun s i => (hxd s i).2, ?_⟩
  have hD : ∀ s i, HasDerivAt (fun t => vertex (curve P v t) s i) (xd s i) 0 :=
    fun s i => (hxd s i).1
  have hj : ∀ j ∈ (univ : Finset (Face n)),
      HasDerivAt (fun t => dot3 (bendD (P.normal j) (v j) t) (moment (curve P v t) j))
        (dot3 (-(dot3 (v j) (v j)) • P.normal j) (moment (curve P v 0) j) +
          dot3 (bendD (P.normal j) (v j) 0) (momD P v xd j)) 0 :=
    fun j _ => hasDerivAt_dot3 (bendD_hasDerivAt _ _) (moment_hasDeriv P v hT xd hD j)
  have hsum := HasDerivAt.sum hj
  have hsum' : HasDerivAt
      (fun t => ∑ j, dot3 (bendD (P.normal j) (v j) t) (moment (curve P v t) j))
      (∑ j, (dot3 (-(dot3 (v j) (v j)) • P.normal j) (moment (curve P v 0) j) +
          dot3 (bendD (P.normal j) (v j) 0) (momD P v xd j))) 0 := by
    refine hsum.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
    funext t
    rw [Finset.sum_apply]
  have h3 := hsum'.const_mul (-3)
  have hfun : momentRate P v =
      fun t => -3 * ∑ j, dot3 (bendD (P.normal j) (v j) t) (moment (curve P v t) j) := by
    funext t
    simp only [momentRate, deriv_bend]
  rw [hfun]
  refine h3.congr_deriv ?_
  rw [curve_zero P v hT]
  simp only [bendD_zero, dot_smul_left, moment_normal P hT hP]
  rw [sum_add_distrib]
  simp only [neg_mul, sum_neg_distrib]
  ring

/-- Finite algebraic identity for vertex derivatives `xd` satisfying the
differentiated plane equations. -/
def VariationAlgebra (P : Planes n) : Prop :=
  ∀ v : Face n → Vec3, (∀ j, dot3 (v j) (P.normal j) = 0) → (∀ s, v (cap s) = 0) →
    ∀ xd : Bool → Fin n → Vec3, VertexEqs P v xd →
      (∑ j, dot3 (v j) (v j) * area P j) - ∑ j, dot3 (v j) (momD P v xd j) = variation P v

theorem rate_of_algebra (P : Planes n) (hT : Tangent P) (hP : OpenPrism P)
    (h : VariationAlgebra P) : SecondVariationAt0 P := by
  intro v hv hcap
  obtain ⟨xd, hE, hd⟩ := momentRate_hasDeriv P v hT hP
  rw [h v hv hcap xd hE] at hd
  exact hd

theorem minimum_tangent_centered_stable_of_algebra
    (h2 : ∀ Q : Planes n, OpenPrism Q → Tangent Q → VariationAlgebra Q) :
    ∀ P : Planes n, Minimum P → Tangent P → Centered P ∧ Stable P :=
  minimum_tangent_centered_stable_of_rate
    (fun Q hQ hT => rate_of_algebra Q hT hQ (h2 Q hQ hT))

end
end SteinitzPrism.Mesh
