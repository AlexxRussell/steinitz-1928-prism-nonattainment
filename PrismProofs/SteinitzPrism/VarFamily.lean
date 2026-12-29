module

public import PrismProofs.SteinitzPrism.VarFlux

@[expose] public section

/-! The raw first variation for an arbitrary differentiable family of unit normals
(levels `1`) at an arbitrary time. Applied to the rational curve this gives the
derivative of `t ↦ surface (curve P v t)` at every small `t`, which narrows the
second-variation obligation to differentiating the explicit moment rate at `0`. -/
namespace SteinitzPrism.Mesh
noncomputable section
open Finset Filter Topology

variable {n : ℕ}

def fam (Nf : Face n → ℝ → Vec3) (t : ℝ) : Planes n where
  normal j := Nf j t
  level _ := 1

theorem meet_hasDerivAt' {A B C : ℝ → Vec3} {A' B' C' : Vec3} {t0 : ℝ}
    (hA : HasDerivAt A A' t0) (hB : HasDerivAt B B' t0) (hC : HasDerivAt C C' t0)
    (cA : Continuous A) (cB : Continuous B) (cC : Continuous C)
    (h0 : det3 (A t0) (B t0) (C t0) ≠ 0) :
    ∃ x' : Vec3, HasDerivAt (fun t => meet (A t) (B t) (C t) 1 1 1) x' t0 ∧
      dot3 (A t0) x' = -dot3 A' (meet (A t0) (B t0) (C t0) 1 1 1) ∧
      dot3 (B t0) x' = -dot3 B' (meet (A t0) (B t0) (C t0) 1 1 1) ∧
      dot3 (C t0) x' = -dot3 C' (meet (A t0) (B t0) (C t0) 1 1 1) := by
  have hdet := hasDerivAt_det3 hA hB hC
  have hinv := hdet.inv h0
  have hcr := ((hasDerivAt_cross3 hB hC).add (hasDerivAt_cross3 hC hA)).add
    (hasDerivAt_cross3 hA hB)
  have hm0 := hinv.smul hcr
  have heq : (fun t => meet (A t) (B t) (C t) 1 1 1) = fun t =>
      (det3 (A t) (B t) (C t))⁻¹ • (cross3 (B t) (C t) + cross3 (C t) (A t) + cross3 (A t) (B t)) := by
    funext t; simp only [meet, one_smul]
  obtain ⟨x', hm⟩ : ∃ x', HasDerivAt (fun t => meet (A t) (B t) (C t) 1 1 1) x' t0 :=
    ⟨_, hm0.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq)⟩
  have hev : ∀ᶠ t in 𝓝 t0, det3 (A t) (B t) (C t) ≠ 0 :=
    (continuous_det3 cA cB cC).continuousAt.eventually_ne h0
  refine ⟨x', hm, ?_, ?_, ?_⟩
  · have h1 := hasDerivAt_dot3 hA hm
    have h2 : HasDerivAt (fun t => dot3 (A t) (meet (A t) (B t) (C t) 1 1 1)) 0 t0 := by
      apply (hasDerivAt_const t0 (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [hev] with t ht
      exact (meet_dots _ _ _ ht).1
    have := h1.unique h2
    linarith
  · have h1 := hasDerivAt_dot3 hB hm
    have h2 : HasDerivAt (fun t => dot3 (B t) (meet (A t) (B t) (C t) 1 1 1)) 0 t0 := by
      apply (hasDerivAt_const t0 (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [hev] with t ht
      exact (meet_dots _ _ _ ht).2.1
    have := h1.unique h2
    linarith
  · have h1 := hasDerivAt_dot3 hC hm
    have h2 : HasDerivAt (fun t => dot3 (C t) (meet (A t) (B t) (C t) 1 1 1)) 0 t0 := by
      apply (hasDerivAt_const t0 (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [hev] with t ht
      exact (meet_dots _ _ _ ht).2.2
    have := h1.unique h2
    linarith

theorem fam_vertex_hasDeriv (Nf : Face n → ℝ → Vec3) (Nf' : Face n → Vec3) (t0 : ℝ)
    (hd : ∀ j, HasDerivAt (Nf j) (Nf' j) t0) (hc : ∀ j, Continuous (Nf j))
    (hP : OpenPrism (fam Nf t0)) (s : Bool) (i : Fin n) :
    ∃ x' : Vec3, HasDerivAt (fun t => vertex (fam Nf t) s i) x' t0 ∧
      dot3 ((fam Nf t0).normal (cap s)) x' = -dot3 (Nf' (cap s)) (vertex (fam Nf t0) s i) ∧
      dot3 ((fam Nf t0).normal (side i)) x' = -dot3 (Nf' (side i)) (vertex (fam Nf t0) s i) ∧
      dot3 ((fam Nf t0).normal (side (succ i))) x' =
        -dot3 (Nf' (side (succ i))) (vertex (fam Nf t0) s i) := by
  obtain ⟨x', hx, h1, h2, h3⟩ := meet_hasDerivAt' (hd (cap s)) (hd (side i)) (hd (side (succ i)))
    (hc _) (hc _) (hc _) (det_ne_of_open hP s i)
  exact ⟨x', hx, h1, h2, h3⟩

theorem fam_edgeI_hasDeriv (Nf : Face n → ℝ → Vec3) (Nf' : Face n → Vec3) (t0 : ℝ)
    (hd : ∀ j, HasDerivAt (Nf j) (Nf' j) t0) (xd : Bool → Fin n → Vec3)
    (hxd : ∀ s i, HasDerivAt (fun t => vertex (fam Nf t) s i) (xd s i) t0) (i : Fin n) :
    HasDerivAt (fun t => edgeI (fam Nf t) i) (edgeD (fam Nf t0) Nf' xd i) t0 := by
  have e1 := hasDerivAt_det3 ((hd (cap true)).sub (hd (side (succ i)))) (hxd true i)
    (hxd true (succ i))
  have e2 := hasDerivAt_det3 ((hd (side (succ i))).sub (hd (cap false))) (hxd false i)
    (hxd false (succ i))
  have e3 := hasDerivAt_det3 ((hd (side i)).sub (hd (side (succ i)))) (hxd false i) (hxd true i)
  exact HasDerivAt.congr_deriv (f := fun t => edgeI (fam Nf t) i) ((e1.add e2).add e3) rfl

/-- First variation for any differentiable family of unit normals with levels `1`. -/
theorem fam_first_variation (Nf : Face n → ℝ → Vec3) (Nf' : Face n → Vec3) (t0 : ℝ)
    (hd : ∀ j, HasDerivAt (Nf j) (Nf' j) t0) (hc : ∀ j, Continuous (Nf j))
    (hP : OpenPrism (fam Nf t0)) (hv : ∀ j, dot3 (Nf' j) (Nf j t0) = 0) :
    HasDerivAt (fun t => surface (fam Nf t))
      (-3 * ∑ j, dot3 (Nf' j) (moment (fam Nf t0) j)) t0 := by
  have hT : Tangent (fam Nf t0) := fun _ => rfl
  choose xd hxd using fam_vertex_hasDeriv Nf Nf' t0 hd hc hP
  have hD : ∀ s i, HasDerivAt (fun t => vertex (fam Nf t) s i) (xd s i) t0 :=
    fun s i => (hxd s i).1
  have hE : VertexEqs (fam Nf t0) Nf' xd := fun s i => (hxd s i).2
  have hsum := HasDerivAt.sum (u := univ) (fun i _ => fam_edgeI_hasDeriv Nf Nf' t0 hd xd hD i)
  have hsum' : HasDerivAt (fun t => ∑ i, edgeI (fam Nf t) i) (∑ i, edgeD (fam Nf t0) Nf' xd i)
      t0 := by
    refine hsum.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
    funext t
    rw [Finset.sum_apply]
  have hf := hsum'.div_const 2
  have hfun : (fun t => surface (fam Nf t)) = fun t => (∑ i, edgeI (fam Nf t) i) / 2 := by
    funext t; exact surface_edge _
  rw [hfun]
  refine hf.congr_deriv ?_
  rw [sum_congr rfl (fun i _ => edgeD_split (fam Nf t0) Nf' hT hP xd hE i), sum_sub_distrib,
    sum_add_distrib, sum_wTerm (fam Nf t0) Nf' hT hP hv, sum_tau (fam Nf t0) xd,
    sum_flux (fam Nf t0) Nf' hT hP hv]
  ring

/-! ### Along the rational curve, at every small time -/

theorem bend_hasDerivAt (N v : Vec3) (t : ℝ) : HasDerivAt (bend N v) (deriv (bend N v) t) t := by
  have hq := ((hasDerivAt_pow 2 t).mul_const (dot3 v v)).div_const 4
  have hc := (hq.const_add 1).inv (bend_den_pos v t).ne'
  have hw := ((hq.const_sub 1).smul_const N).add ((hasDerivAt_id t).smul_const v)
  have h : HasDerivAt (bend N v) _ t := hc.smul hw
  exact h.differentiableAt.hasDerivAt

theorem bend_deriv_tangent (N v : Vec3) (hN : dot3 N N = 1) (hv : dot3 v N = 0) (t : ℝ) :
    dot3 (deriv (bend N v) t) (bend N v t) = 0 := by
  have h1 := hasDerivAt_dot3 (bend_hasDerivAt N v t) (bend_hasDerivAt N v t)
  have h2 : HasDerivAt (fun s => dot3 (bend N v s) (bend N v s)) 0 t := by
    have e : (fun s => dot3 (bend N v s) (bend N v s)) = fun _ => (1 : ℝ) :=
      funext fun s => bend_unit N v s hN hv
    rw [e]
    exact hasDerivAt_const t 1
  have h3 := h1.unique h2
  have e : dot3 (bend N v t) (deriv (bend N v) t) = dot3 (deriv (bend N v) t) (bend N v t) := by
    vnorm
  linarith

/-- The explicit derivative of `t ↦ surface (curve P v t)`: minus three times the
moment rate. -/
def momentRate (P : Planes n) (v : Face n → Vec3) (t : ℝ) : ℝ :=
  -3 * ∑ j, dot3 (deriv (bend (P.normal j) (v j)) t) (moment (curve P v t) j)

theorem curve_first_variation_near (P : Planes n) (v : Face n → Vec3) (hT : Tangent P)
    (hP : OpenPrism P) (hv : ∀ j, dot3 (v j) (P.normal j) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => surface (curve P v s)) (momentRate P v t) t := by
  filter_upwards [curve_open P v hT hP hv] with t ht
  exact fam_first_variation (fun j => bend (P.normal j) (v j))
    (fun j => deriv (bend (P.normal j) (v j)) t) t (fun j => bend_hasDerivAt _ _ t)
    (fun j => continuous_bend _ _) ht (fun j => bend_deriv_tangent _ _ (hP.unit j) (hv j) t)

end
end SteinitzPrism.Mesh
