module

public import PrismProofs.SteinitzPrism.VarBase
public import PrismProofs.SteinitzPrism.VarAlg
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-! The raw first variation of `surface` along the rational unit-normal curve,
by cancellation of edge fluxes. No stationarity is assumed. -/
namespace SteinitzPrism.Mesh
noncomputable section
open Finset Filter Topology

variable {n : ℕ}

/-! ### Edge form of the surface -/

/-- The three edges attached to the index `i`: top, bottom and vertical. -/
def edgeI (P : Planes n) (i : Fin n) : ℝ :=
  det3 (P.normal (cap true) - P.normal (side (succ i))) (vertex P true i) (vertex P true (succ i)) +
  det3 (P.normal (side (succ i)) - P.normal (cap false)) (vertex P false i)
    (vertex P false (succ i)) +
  det3 (P.normal (side i) - P.normal (side (succ i))) (vertex P false i) (vertex P true i)

def sideG (P : Planes n) (i j : Fin n) : ℝ :=
  det3 (P.normal (side i)) (vertex P false j) (vertex P false i) +
  det3 (P.normal (side i)) (vertex P true i) (vertex P true j) +
  det3 (P.normal (side i)) (vertex P true j) (vertex P false j)

theorem surface_edge (P : Planes n) : surface P = (∑ i, edgeI P i) / 2 := by
  have hsum : surface P = area P (cap true) + area P (cap false) + ∑ i, area P (side i) := by
    simp only [surface, Fintype.sum_sum_type, Fintype.sum_bool]
  have hT : area P (cap true) =
      ∑ i, volEdge (P.normal (cap true)) (vertex P true i) (vertex P true (succ i)) := by
    simp [area]
  have hB : area P (cap false) =
      -∑ i, volEdge (P.normal (cap false)) (vertex P false i) (vertex P false (succ i)) := by
    simp [area]
  have hS : ∀ i, area P (side i) =
      (sideG P i (prev i) + det3 (P.normal (side i)) (vertex P false i) (vertex P true i)) / 2 := by
    intro i
    simp only [area, sideG]
    rw [volEdge_quad]
    ring
  have hE : ∀ i, edgeI P i =
      2 * volEdge (P.normal (cap true)) (vertex P true i) (vertex P true (succ i)) -
      2 * volEdge (P.normal (cap false)) (vertex P false i) (vertex P false (succ i)) +
      sideG P (succ i) i + det3 (P.normal (side i)) (vertex P false i) (vertex P true i) := by
    intro i
    simp only [edgeI, sideG]
    vnorm
  rw [hsum, hT, hB, sum_congr rfl (fun i _ => hS i), ← sum_div, sum_add_distrib,
    sum_prev_shift (sideG P), sum_congr rfl (fun i _ => hE i)]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

/-! ### Derivatives of coordinate functions -/

theorem hd_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).1) f'.1 t := by
  have h := HasFDerivAt.comp_hasDerivAt (x := t) (l := @Prod.fst E F)
    (l' := ContinuousLinearMap.fst ℝ E F) hasFDerivAt_fst hf
  exact h

theorem hd_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).2) f'.2 t := by
  have h := HasFDerivAt.comp_hasDerivAt (x := t) (l := @Prod.snd E F)
    (l' := ContinuousLinearMap.snd ℝ E F) hasFDerivAt_snd hf
  exact h

theorem hd1 {f : ℝ → Vec3} {f' : Vec3} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).1) f'.1 t := hd_fst hf
theorem hd2 {f : ℝ → Vec3} {f' : Vec3} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).2.1) f'.2.1 t := hd_fst (hd_snd hf)
theorem hd3 {f : ℝ → Vec3} {f' : Vec3} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).2.2) f'.2.2 t := hd_snd (hd_snd hf)

theorem hasDerivAt_dot3 {f g : ℝ → Vec3} {f' g' : Vec3} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => dot3 (f s) (g s)) (dot3 f' (g t) + dot3 (f t) g') t := by
  have h := (((hd1 hf).mul (hd1 hg)).add ((hd2 hf).mul (hd2 hg))).add ((hd3 hf).mul (hd3 hg))
  refine HasDerivAt.congr_deriv (f := fun s => dot3 (f s) (g s)) h ?_
  simp only [dot3]
  ring

theorem hasDerivAt_cross3 {f g : ℝ → Vec3} {f' g' : Vec3} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => cross3 (f s) (g s)) (cross3 f' (g t) + cross3 (f t) g') t := by
  have c1 := ((hd2 hf).mul (hd3 hg)).sub ((hd3 hf).mul (hd2 hg))
  have c2 := ((hd3 hf).mul (hd1 hg)).sub ((hd1 hf).mul (hd3 hg))
  have c3 := ((hd1 hf).mul (hd2 hg)).sub ((hd2 hf).mul (hd1 hg))
  refine HasDerivAt.congr_deriv (f := fun s => cross3 (f s) (g s)) (c1.prodMk (c2.prodMk c3)) ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [cross3, Prod.fst_add, Prod.snd_add] <;> ring

theorem hasDerivAt_det3 {f g h : ℝ → Vec3} {f' g' h' : Vec3} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => det3 (f s) (g s) (h s))
      (det3 f' (g t) (h t) + det3 (f t) g' (h t) + det3 (f t) (g t) h') t := by
  refine HasDerivAt.congr_deriv (f := fun s => det3 (f s) (g s) (h s))
    (hasDerivAt_dot3 hf (hasDerivAt_cross3 hg hh)) ?_
  vnorm

theorem hasDerivAt_bend (N v : Vec3) : HasDerivAt (bend N v) v 0 := by
  have hq := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (dot3 v v)).div_const 4
  have hc := (hq.const_add 1).inv (by norm_num)
  have hw := ((hq.const_sub 1).smul_const N).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  refine HasDerivAt.congr_deriv (f := bend N v) (hc.smul hw) ?_
  simp

/-- Derivative of a Cramer vertex, characterised by the differentiated plane equations. -/
theorem meet_hasDeriv {A B C : ℝ → Vec3} {A' B' C' : Vec3} (hA : HasDerivAt A A' 0)
    (hB : HasDerivAt B B' 0) (hC : HasDerivAt C C' 0) (cA : Continuous A) (cB : Continuous B)
    (cC : Continuous C) (h0 : det3 (A 0) (B 0) (C 0) ≠ 0) :
    ∃ x' : Vec3, HasDerivAt (fun t => meet (A t) (B t) (C t) 1 1 1) x' 0 ∧
      dot3 (A 0) x' = -dot3 A' (meet (A 0) (B 0) (C 0) 1 1 1) ∧
      dot3 (B 0) x' = -dot3 B' (meet (A 0) (B 0) (C 0) 1 1 1) ∧
      dot3 (C 0) x' = -dot3 C' (meet (A 0) (B 0) (C 0) 1 1 1) := by
  have hdet := hasDerivAt_det3 hA hB hC
  have hinv := hdet.inv h0
  have hcr := ((hasDerivAt_cross3 hB hC).add (hasDerivAt_cross3 hC hA)).add
    (hasDerivAt_cross3 hA hB)
  have hm0 := hinv.smul hcr
  have heq : (fun t => meet (A t) (B t) (C t) 1 1 1) = fun t =>
      (det3 (A t) (B t) (C t))⁻¹ • (cross3 (B t) (C t) + cross3 (C t) (A t) + cross3 (A t) (B t)) := by
    funext t; simp only [meet, one_smul]
  obtain ⟨x', hm⟩ : ∃ x', HasDerivAt (fun t => meet (A t) (B t) (C t) 1 1 1) x' 0 :=
    ⟨_, hm0.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq)⟩
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), det3 (A t) (B t) (C t) ≠ 0 :=
    (continuous_det3 cA cB cC).continuousAt.eventually_ne h0
  refine ⟨x', hm, ?_, ?_, ?_⟩
  · have h1 := hasDerivAt_dot3 hA hm
    have h2 : HasDerivAt (fun t => dot3 (A t) (meet (A t) (B t) (C t) 1 1 1)) 0 0 := by
      apply (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [hev] with t ht
      exact (meet_dots _ _ _ ht).1
    have := h1.unique h2
    linarith
  · have h1 := hasDerivAt_dot3 hB hm
    have h2 : HasDerivAt (fun t => dot3 (B t) (meet (A t) (B t) (C t) 1 1 1)) 0 0 := by
      apply (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [hev] with t ht
      exact (meet_dots _ _ _ ht).2.1
    have := h1.unique h2
    linarith
  · have h1 := hasDerivAt_dot3 hC hm
    have h2 : HasDerivAt (fun t => dot3 (C t) (meet (A t) (B t) (C t) 1 1 1)) 0 0 := by
      apply (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [hev] with t ht
      exact (meet_dots _ _ _ ht).2.2
    have := h1.unique h2
    linarith

theorem det_ne_of_open {P : Planes n} (hP : OpenPrism P) (s : Bool) (i : Fin n) :
    det3 (P.normal (cap s)) (P.normal (side i)) (P.normal (side (succ i))) ≠ 0 := by
  intro h0
  have := hP.orient s i
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this

theorem vertex_tangent (P : Planes n) (hT : Tangent P) (s : Bool) (i : Fin n) :
    meet (P.normal (cap s)) (P.normal (side i)) (P.normal (side (succ i))) 1 1 1 =
      vertex P s i := by
  have hT' : ∀ j, P.level j = 1 := hT
  simp only [vertex, hT']

theorem vertex_dots (P : Planes n) (hT : Tangent P) (hP : OpenPrism P) (s : Bool) (i : Fin n) :
    dot3 (P.normal (cap s)) (vertex P s i) = 1 ∧ dot3 (P.normal (side i)) (vertex P s i) = 1 ∧
      dot3 (P.normal (side (succ i))) (vertex P s i) = 1 := by
  rw [← vertex_tangent P hT]
  exact meet_dots _ _ _ (det_ne_of_open hP s i)

theorem vertex_hasDeriv (P : Planes n) (v : Face n → Vec3) (hT : Tangent P) (hP : OpenPrism P)
    (s : Bool) (i : Fin n) :
    ∃ x' : Vec3, HasDerivAt (fun t => vertex (curve P v t) s i) x' 0 ∧
      dot3 (P.normal (cap s)) x' = -dot3 (v (cap s)) (vertex P s i) ∧
      dot3 (P.normal (side i)) x' = -dot3 (v (side i)) (vertex P s i) ∧
      dot3 (P.normal (side (succ i))) x' = -dot3 (v (side (succ i))) (vertex P s i) := by
  obtain ⟨x', hx, h1, h2, h3⟩ := meet_hasDeriv (hasDerivAt_bend (P.normal (cap s)) (v (cap s)))
    (hasDerivAt_bend (P.normal (side i)) (v (side i)))
    (hasDerivAt_bend (P.normal (side (succ i))) (v (side (succ i))))
    (continuous_bend _ _) (continuous_bend _ _) (continuous_bend _ _)
    (by simpa only [bend_zero] using det_ne_of_open hP s i)
  simp only [bend_zero, vertex_tangent P hT] at h1 h2 h3
  exact ⟨x', hx, h1, h2, h3⟩

/-! ### Derivative of the edge form -/

/-- The derivative of `edgeI` along the curve: both adjacent normals and both endpoints move. -/
def edgeD (P : Planes n) (v : Face n → Vec3) (xd : Bool → Fin n → Vec3) (i : Fin n) : ℝ :=
  ((det3 (v (cap true) - v (side (succ i))) (vertex P true i) (vertex P true (succ i)) +
    det3 (P.normal (cap true) - P.normal (side (succ i))) (xd true i) (vertex P true (succ i)) +
    det3 (P.normal (cap true) - P.normal (side (succ i))) (vertex P true i) (xd true (succ i))) +
   (det3 (v (side (succ i)) - v (cap false)) (vertex P false i) (vertex P false (succ i)) +
    det3 (P.normal (side (succ i)) - P.normal (cap false)) (xd false i) (vertex P false (succ i)) +
    det3 (P.normal (side (succ i)) - P.normal (cap false)) (vertex P false i)
      (xd false (succ i)))) +
  (det3 (v (side i) - v (side (succ i))) (vertex P false i) (vertex P true i) +
   det3 (P.normal (side i) - P.normal (side (succ i))) (xd false i) (vertex P true i) +
   det3 (P.normal (side i) - P.normal (side (succ i))) (vertex P false i) (xd true i))

theorem edgeI_hasDeriv (P : Planes n) (v : Face n → Vec3) (hT : Tangent P)
    (xd : Bool → Fin n → Vec3)
    (hxd : ∀ s i, HasDerivAt (fun t => vertex (curve P v t) s i) (xd s i) 0) (i : Fin n) :
    HasDerivAt (fun t => edgeI (curve P v t) i) (edgeD P v xd i) 0 := by
  have e1 := hasDerivAt_det3 ((hasDerivAt_bend (P.normal (cap true)) (v (cap true))).sub
    (hasDerivAt_bend (P.normal (side (succ i))) (v (side (succ i))))) (hxd true i)
    (hxd true (succ i))
  have e2 := hasDerivAt_det3 ((hasDerivAt_bend (P.normal (side (succ i))) (v (side (succ i)))).sub
    (hasDerivAt_bend (P.normal (cap false)) (v (cap false)))) (hxd false i) (hxd false (succ i))
  have e3 := hasDerivAt_det3 ((hasDerivAt_bend (P.normal (side i)) (v (side i))).sub
    (hasDerivAt_bend (P.normal (side (succ i))) (v (side (succ i))))) (hxd false i) (hxd true i)
  refine HasDerivAt.congr_deriv (f := fun t => edgeI (curve P v t) i) ((e1.add e2).add e3) ?_
  simp only [Pi.sub_apply, bend_zero, curve_zero P v hT, edgeD]

/-! ### Edge-flux cancellation -/

def wTerm (P : Planes n) (v : Face n → Vec3) (i : Fin n) : ℝ :=
  det3 (v (cap true) - v (side (succ i))) (vertex P true i) (vertex P true (succ i)) +
  det3 (v (side (succ i)) - v (cap false)) (vertex P false i) (vertex P false (succ i)) +
  det3 (v (side i) - v (side (succ i))) (vertex P false i) (vertex P true i)

def tauTerm (P : Planes n) (xd : Bool → Fin n → Vec3) (i : Fin n) : ℝ :=
  (det3 (xd true i) (vertex P true i) (P.normal (cap true) - P.normal (side (succ i))) -
    det3 (xd true (succ i)) (vertex P true (succ i))
      (P.normal (cap true) - P.normal (side (succ i)))) +
  (det3 (xd false i) (vertex P false i) (P.normal (side (succ i)) - P.normal (cap false)) -
    det3 (xd false (succ i)) (vertex P false (succ i))
      (P.normal (side (succ i)) - P.normal (cap false))) +
  (det3 (xd false i) (vertex P false i) (P.normal (side i) - P.normal (side (succ i))) -
    det3 (xd true i) (vertex P true i) (P.normal (side i) - P.normal (side (succ i))))

def fluxTerm (P : Planes n) (v : Face n → Vec3) (i : Fin n) : ℝ :=
  det3 (P.normal (cap true)) (vertex P true i) (vertex P true (succ i)) *
      (dot3 (v (cap true)) (vertex P true i) + dot3 (v (cap true)) (vertex P true (succ i))) +
  det3 (P.normal (cap true)) (vertex P true i) (vertex P true (succ i)) *
      (dot3 (v (side (succ i))) (vertex P true i) +
        dot3 (v (side (succ i))) (vertex P true (succ i))) +
  det3 (P.normal (side (succ i))) (vertex P false i) (vertex P false (succ i)) *
      (dot3 (v (side (succ i))) (vertex P false i) +
        dot3 (v (side (succ i))) (vertex P false (succ i))) +
  det3 (P.normal (side (succ i))) (vertex P false i) (vertex P false (succ i)) *
      (dot3 (v (cap false)) (vertex P false i) + dot3 (v (cap false)) (vertex P false (succ i))) +
  det3 (P.normal (side i)) (vertex P false i) (vertex P true i) *
      (dot3 (v (side i)) (vertex P false i) + dot3 (v (side i)) (vertex P true i)) +
  det3 (P.normal (side i)) (vertex P false i) (vertex P true i) *
      (dot3 (v (side (succ i))) (vertex P false i) + dot3 (v (side (succ i))) (vertex P true i))

/-- Hypotheses on the vertex derivatives: the differentiated plane equations. -/
def VertexEqs (P : Planes n) (v : Face n → Vec3) (xd : Bool → Fin n → Vec3) : Prop :=
  ∀ s i, dot3 (P.normal (cap s)) (xd s i) = -dot3 (v (cap s)) (vertex P s i) ∧
    dot3 (P.normal (side i)) (xd s i) = -dot3 (v (side i)) (vertex P s i) ∧
    dot3 (P.normal (side (succ i))) (xd s i) = -dot3 (v (side (succ i))) (vertex P s i)

theorem cross_ne_13 {A B C : Vec3} (h : det3 A B C ≠ 0) : dot3 (cross3 A C) (cross3 A C) ≠ 0 := by
  have h' : det3 B C A ≠ 0 := by
    have : det3 B C A = det3 A B C := by vnorm
    rwa [this]
  have := cross_ne_of_det h'
  have e : dot3 (cross3 A C) (cross3 A C) = dot3 (cross3 C A) (cross3 C A) := by vnorm
  rwa [e]

theorem cross_ne_31 {A B C : Vec3} (h : det3 A B C ≠ 0) : dot3 (cross3 C A) (cross3 C A) ≠ 0 := by
  have h' : det3 B C A ≠ 0 := by
    have : det3 B C A = det3 A B C := by vnorm
    rwa [this]
  exact cross_ne_of_det h'

theorem edgeD_split (P : Planes n) (v : Face n → Vec3) (hT : Tangent P) (hP : OpenPrism P)
    (xd : Bool → Fin n → Vec3) (hxd : VertexEqs P v xd) (i : Fin n) :
    edgeD P v xd i = wTerm P v i + tauTerm P xd i - fluxTerm P v i := by
  obtain ⟨hTi, hSi, hSsi⟩ := vertex_dots P hT hP true i
  obtain ⟨hTsi, hSsi', hSssi⟩ := vertex_dots P hT hP true (succ i)
  obtain ⟨hBi, hSi0, hSsi0⟩ := vertex_dots P hT hP false i
  obtain ⟨hBsi, hSsi0', hSssi0⟩ := vertex_dots P hT hP false (succ i)
  have uT := hP.unit (cap true)
  have uB := hP.unit (cap false)
  have uS := hP.unit (side i)
  have uSs := hP.unit (side (succ i))
  obtain ⟨d1, d2, d3⟩ := hxd true i
  obtain ⟨d4, d5, d6⟩ := hxd true (succ i)
  obtain ⟨d7, d8, d9⟩ := hxd false i
  obtain ⟨d10, d11, d12⟩ := hxd false (succ i)
  have g1 := edge_flux _ _ _ _ _ _ _ _
    (cross_edge _ _ _ _ uT uSs hTi hTsi hSsi hSsi' (cross_ne_13 (det_ne_of_open hP true i)))
    d1 d3 d4 d5
  have g2 := edge_flux _ _ _ _ _ _ _ _
    (cross_edge _ _ _ _ uSs uB hSsi0 hSsi0' hBi hBsi (cross_ne_31 (det_ne_of_open hP false i)))
    d9 d7 d11 d10
  have g3 := edge_flux _ _ _ _ _ _ _ _
    (cross_edge _ _ _ _ uS uSs hSi0 hSi hSsi0 hSsi (cross_ne_of_det (det_ne_of_open hP true i)))
    d8 d9 d2 d3
  unfold edgeD wTerm tauTerm fluxTerm
  linear_combination g1 + g2 + g3

theorem sum_tau (P : Planes n) (xd : Bool → Fin n → Vec3) : ∑ i, tauTerm P xd i = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : Fin n → ℝ, ∀ j, p j =
      -det3 (xd true j) (vertex P true j) (P.normal (cap true) - P.normal (side j)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin n → ℝ, ∀ j, q j =
      -det3 (xd false j) (vertex P false j) (P.normal (side j) - P.normal (cap false)) :=
    ⟨_, fun _ => rfl⟩
  have h : ∀ i, tauTerm P xd i = (p (succ i) - p i) + (q (succ i) - q i) := by
    intro i
    rw [hp, hp, hq, hq]
    unfold tauTerm
    vnorm
  rw [sum_congr rfl (fun i _ => h i), sum_add_distrib, sum_telescope, sum_telescope, add_zero]

theorem sum_wTerm (P : Planes n) (v : Face n → Vec3) (hT : Tangent P) (hP : OpenPrism P)
    (hv : ∀ j, dot3 (v j) (P.normal j) = 0) : ∑ i, wTerm P v i = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : Fin n → ℝ, ∀ j, g j =
      det3 (v (cap true)) (P.normal (cap true)) (vertex P true j) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin n → ℝ, ∀ j, h j =
      det3 (v (cap false)) (P.normal (cap false)) (vertex P false j) := ⟨_, fun _ => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin n → ℝ, ∀ j, k j =
      det3 (v (side j)) (P.normal (side j)) (vertex P false j) -
        det3 (v (side j)) (P.normal (side j)) (vertex P true j) := ⟨_, fun _ => rfl⟩
  have hw : ∀ i, wTerm P v i = (g (succ i) - g i) - (h (succ i) - h i) + (k (succ i) - k i) := by
    intro i
    rw [hg, hg, hh, hh, hk, hk]
    obtain ⟨hTi, hSi, hSsi⟩ := vertex_dots P hT hP true i
    obtain ⟨hTsi, hSsi', hSssi⟩ := vertex_dots P hT hP true (succ i)
    obtain ⟨hBi, hSi0, hSsi0⟩ := vertex_dots P hT hP false i
    obtain ⟨hBsi, hSsi0', hSssi0⟩ := vertex_dots P hT hP false (succ i)
    have e1 := plane_det _ _ _ _ (hP.unit (cap true)) hTi hTsi (hv (cap true))
    have e2 := plane_det _ _ _ _ (hP.unit (side (succ i))) hSsi hSsi' (hv (side (succ i)))
    have e3 := plane_det _ _ _ _ (hP.unit (side (succ i))) hSsi0 hSsi0' (hv (side (succ i)))
    have e4 := plane_det _ _ _ _ (hP.unit (cap false)) hBi hBsi (hv (cap false))
    have e5 := plane_det _ _ _ _ (hP.unit (side i)) hSi0 hSi (hv (side i))
    have e6 := plane_det _ _ _ _ (hP.unit (side (succ i))) hSsi0 hSsi (hv (side (succ i)))
    unfold wTerm
    rw [det3_sub_left, det3_sub_left, det3_sub_left]
    linear_combination e1 - e2 + e3 - e4 + e5 - e6
  rw [sum_congr rfl (fun i _ => hw i), sum_add_distrib, sum_sub_distrib, sum_telescope,
    sum_telescope, sum_telescope]
  simp

/-! ### Moments -/

theorem dot3_sum (v : Vec3) (w : Fin n → Vec3) : dot3 v (∑ i, w i) = ∑ i, dot3 v (w i) := by
  simp only [dot3, Prod.fst_sum, Prod.snd_sum, mul_sum, ← sum_add_distrib]

/-- Oriented triangle form of six times the side moment, fan from the tangency point. -/
def sideFlux (P : Planes n) (v : Face n → Vec3) (j : Fin n) : ℝ :=
  det3 (P.normal (side j)) (vertex P false (prev j)) (vertex P false j) *
      (dot3 (v (side j)) (vertex P false (prev j)) + dot3 (v (side j)) (vertex P false j)) +
  det3 (P.normal (side j)) (vertex P false j) (vertex P true j) *
      (dot3 (v (side j)) (vertex P false j) + dot3 (v (side j)) (vertex P true j)) +
  det3 (P.normal (side j)) (vertex P true j) (vertex P true (prev j)) *
      (dot3 (v (side j)) (vertex P true j) + dot3 (v (side j)) (vertex P true (prev j))) +
  det3 (P.normal (side j)) (vertex P true (prev j)) (vertex P false (prev j)) *
      (dot3 (v (side j)) (vertex P true (prev j)) + dot3 (v (side j)) (vertex P false (prev j)))

theorem side_moment (P : Planes n) (v : Face n → Vec3) (hP : OpenPrism P)
    (hv : ∀ j, dot3 (v j) (P.normal j) = 0) (j : Fin n) :
    6 * dot3 (v (side j)) (moment P (side j)) = sideFlux P v j := by
  simp only [moment, sideFlux]
  rw [triMom_side_dot, green_quad _ _ _ _ _ _ (hP.unit (side j)) (hv (side j))]

theorem cap_moment_true (P : Planes n) (v : Face n → Vec3) (hT : Tangent P)
    (hv : ∀ j, dot3 (v j) (P.normal j) = 0) :
    6 * dot3 (v (cap true)) (moment P (cap true)) =
      ∑ i, det3 (P.normal (cap true)) (vertex P true i) (vertex P true (succ i)) *
        (dot3 (v (cap true)) (vertex P true i) + dot3 (v (cap true)) (vertex P true (succ i))) := by
  have hT' : P.level (cap true) = 1 := hT _
  simp only [moment, hT', ite_true, one_smul, dot3_sum, mul_sum]
  exact sum_congr rfl (fun i _ => triMom_cap_dot _ _ _ _ (hv (cap true)))

theorem cap_moment_false (P : Planes n) (v : Face n → Vec3) (hT : Tangent P)
    (hv : ∀ j, dot3 (v j) (P.normal j) = 0) :
    6 * dot3 (v (cap false)) (moment P (cap false)) =
      -∑ i, det3 (P.normal (cap false)) (vertex P false i) (vertex P false (succ i)) *
        (dot3 (v (cap false)) (vertex P false i) +
          dot3 (v (cap false)) (vertex P false (succ i))) := by
  have hT' : P.level (cap false) = 1 := hT _
  simp only [moment, hT', Bool.false_eq_true, ite_false, neg_smul, one_smul, dot3_neg_right,
    dot3_sum, mul_neg, mul_sum]
  congr 1
  exact sum_congr rfl (fun i _ => triMom_cap_dot _ _ _ _ (hv (cap false)))

theorem sum_face (f : Face n → ℝ) : ∑ j, f j = f (cap true) + f (cap false) + ∑ i, f (side i) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_bool]

theorem sum_flux (P : Planes n) (v : Face n → Vec3) (hT : Tangent P) (hP : OpenPrism P)
    (hv : ∀ j, dot3 (v j) (P.normal j) = 0) :
    ∑ i, fluxTerm P v i = 6 * ∑ j, dot3 (v j) (moment P j) := by
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Fin n → ℝ, ∀ j k, g j k =
      det3 (P.normal (side j)) (vertex P false k) (vertex P false j) *
          (dot3 (v (side j)) (vertex P false k) + dot3 (v (side j)) (vertex P false j)) +
        det3 (P.normal (side j)) (vertex P true j) (vertex P true k) *
          (dot3 (v (side j)) (vertex P true j) + dot3 (v (side j)) (vertex P true k)) +
        det3 (P.normal (side j)) (vertex P true k) (vertex P false k) *
          (dot3 (v (side j)) (vertex P true k) + dot3 (v (side j)) (vertex P false k)) :=
    ⟨_, fun _ _ => rfl⟩
  have h : ∀ i, fluxTerm P v i =
      det3 (P.normal (cap true)) (vertex P true i) (vertex P true (succ i)) *
        (dot3 (v (cap true)) (vertex P true i) + dot3 (v (cap true)) (vertex P true (succ i))) -
      det3 (P.normal (cap false)) (vertex P false i) (vertex P false (succ i)) *
        (dot3 (v (cap false)) (vertex P false i) +
          dot3 (v (cap false)) (vertex P false (succ i))) +
      g (succ i) i +
      det3 (P.normal (side i)) (vertex P false i) (vertex P true i) *
        (dot3 (v (side i)) (vertex P false i) + dot3 (v (side i)) (vertex P true i)) := by
    intro i
    rw [hg]
    obtain ⟨hTi, hSi, hSsi⟩ := vertex_dots P hT hP true i
    obtain ⟨hTsi, hSsi', hSssi⟩ := vertex_dots P hT hP true (succ i)
    obtain ⟨hBi, hSi0, hSsi0⟩ := vertex_dots P hT hP false i
    obtain ⟨hBsi, hSsi0', hSssi0⟩ := vertex_dots P hT hP false (succ i)
    have uT := hP.unit (cap true)
    have uB := hP.unit (cap false)
    have uS := hP.unit (side i)
    have uSs := hP.unit (side (succ i))
    have s1 := edge_swap _ _ _ _ uT uSs hTi hTsi hSsi hSsi'
      (cross_ne_13 (det_ne_of_open hP true i))
    have s2 := edge_swap _ _ _ _ uSs uB hSsi0 hSsi0' hBi hBsi
      (cross_ne_31 (det_ne_of_open hP false i))
    have s3 := edge_swap _ _ _ _ uS uSs hSi0 hSi hSsi0 hSsi
      (cross_ne_of_det (det_ne_of_open hP true i))
    have e : det3 (P.normal (cap false)) (vertex P false i) (vertex P false (succ i)) =
        -det3 (P.normal (cap false)) (vertex P false (succ i)) (vertex P false i) := by vnorm
    unfold fluxTerm
    rw [e, s1, s2, s3]
    ring
  have hsf : ∀ j, sideFlux P v j = g j (prev j) +
      det3 (P.normal (side j)) (vertex P false j) (vertex P true j) *
        (dot3 (v (side j)) (vertex P false j) + dot3 (v (side j)) (vertex P true j)) := by
    intro j; rw [hg]; unfold sideFlux; ring
  rw [sum_congr rfl (fun i _ => h i), sum_face, mul_add, mul_add, cap_moment_true P v hT hv,
    cap_moment_false P v hT hv, mul_sum, sum_congr rfl (fun j _ => side_moment P v hP hv j),
    sum_congr rfl (fun j _ => hsf j)]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [sum_prev_shift g]
  ring

/-! ### The first variation -/

theorem first_variation (P : Planes n) (v : Face n → Vec3) (hT : Tangent P) (hP : OpenPrism P)
    (hv : ∀ j, dot3 (v j) (P.normal j) = 0) :
    HasDerivAt (fun t => surface (curve P v t)) (-3 * ∑ j, dot3 (v j) (moment P j)) 0 := by
  choose xd hxd using vertex_hasDeriv P v hT hP
  have hD : ∀ s i, HasDerivAt (fun t => vertex (curve P v t) s i) (xd s i) 0 :=
    fun s i => (hxd s i).1
  have hE : VertexEqs P v xd := fun s i => (hxd s i).2
  have hsum := HasDerivAt.sum (u := univ) (fun i _ => edgeI_hasDeriv P v hT xd hD i)
  have hsum' : HasDerivAt (fun t => ∑ i, edgeI (curve P v t) i) (∑ i, edgeD P v xd i) 0 := by
    refine hsum.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
    funext t
    rw [Finset.sum_apply]
  have hf := hsum'.div_const 2
  have hfun : (fun t => surface (curve P v t)) = fun t => (∑ i, edgeI (curve P v t) i) / 2 := by
    funext t; exact surface_edge _
  rw [hfun]
  refine hf.congr_deriv ?_
  rw [sum_congr rfl (fun i _ => edgeD_split P v hT hP xd hE i), sum_sub_distrib, sum_add_distrib,
    sum_wTerm P v hT hP hv, sum_tau P xd, sum_flux P v hT hP hv]
  ring

/-! ### Centered -/

theorem moment_normal (P : Planes n) (hT : Tangent P) (hP : OpenPrism P) (j : Face n) :
    dot3 (P.normal j) (moment P j) = area P j := by
  rcases j with s | i
  · cases s
    · have hT' : P.level (cap false) = 1 := hT _
      simp only [moment, area, hT', Bool.false_eq_true, ite_false, neg_smul, one_smul,
        dot3_neg_right, dot3_sum, neg_one_mul]
      congr 1
      refine sum_congr rfl (fun i _ => ?_)
      exact triMom_cap_normal _ _ _ (hP.unit _) (vertex_dots P hT hP false i).1
        (vertex_dots P hT hP false (succ i)).1
    · have hT' : P.level (cap true) = 1 := hT _
      simp only [moment, area, hT', ite_true, one_smul, one_mul, dot3_sum]
      refine sum_congr rfl (fun i _ => ?_)
      exact triMom_cap_normal _ _ _ (hP.unit _) (vertex_dots P hT hP true i).1
        (vertex_dots P hT hP true (succ i)).1
  · simp only [moment, area]
    have h1 := vertex_dots P hT hP false (prev i)
    have h2 := vertex_dots P hT hP false i
    have h3 := vertex_dots P hT hP true i
    have h4 := vertex_dots P hT hP true (prev i)
    rw [succ_prev] at h1 h4
    exact triMom_side_normal _ _ _ _ _ h1.2.2 h2.2.1 h3.2.1 h4.2.2


theorem centered_of_min (P : Planes n) (hM : Minimum P) (hT : Tangent P) : Centered P := by
  have hP := hM.1
  intro j0
  -- first variation vanishes in every tangent direction
  have hzero : ∀ v : Face n → Vec3, (∀ j, dot3 (v j) (P.normal j) = 0) →
      ∑ j, dot3 (v j) (moment P j) = 0 := by
    intro v hv
    have h := (curve_localMin P v hM hT hv).hasDerivAt_eq_zero (first_variation P v hT hP hv)
    linarith
  set N := P.normal j0 with hN
  set m := moment P j0 with hm
  set u : Vec3 := m - dot3 N m • N with hu
  have huN : dot3 u N = 0 := by
    have := hP.unit j0
    rw [← hN] at this
    simp only [hu]
    linear_combination (norm := vnorm) (-dot3 N m) * this
  let v : Face n → Vec3 := fun j => if j = j0 then u else 0
  have hv : ∀ j, dot3 (v j) (P.normal j) = 0 := by
    intro j
    show dot3 (if j = j0 then u else 0) (P.normal j) = 0
    by_cases h : j = j0
    · rw [ite_eq_left h, h, ← hN]; exact huN
    · rw [ite_eq_right h]; vnorm
  have h0 := hzero v hv
  have hs : ∑ j, dot3 (v j) (moment P j) = dot3 u m := by
    rw [Finset.sum_eq_single j0]
    · simp [v, hm]
    · intro b _ hb; simp [v, hb, dot3]
    · intro h; exact absurd (mem_univ j0) h
  rw [hs] at h0
  have huu : dot3 u u = 0 := by
    have e : dot3 u u = dot3 u m - dot3 N m * dot3 u N := by simp only [hu]; vnorm
    rw [e, h0, huN]; ring
  have hu0 := eq_of_dot_self_zero u huu
  have hmN : m = dot3 N m • N := by
    have := congrArg (· + dot3 N m • N) hu0
    simp only [hu, sub_add_cancel, zero_add] at this
    exact this
  -- the normal component of the moment is the area
  have harea : dot3 N m = area P j0 := by
    rw [hN, hm]; exact moment_normal P hT hP j0
  rw [hmN, harea]

end
end SteinitzPrism.Mesh
