module

public import PrismProofs.SteinitzPrism.LimitRegular

@[expose] public section

namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Finset SphereProof Filter Topology
variable {n : ℕ} {d : Trace n} {q : ℕ → Planes n}

theorem limit_le {f g : Trace n → ℝ} (h : Tendsto (fun k => data (q k)) atTop (𝓝 d))
    (cf : Continuous f) (cg : Continuous g) (hq : ∀ k, f (data (q k)) ≤ g (data (q k))) :
    f d ≤ g d :=
  le_of_tendsto_of_tendsto' ((cf.tendsto d).comp h) ((cg.tendsto d).comp h) hq

theorem limit_eq {f g : Trace n → ℝ} (h : Tendsto (fun k => data (q k)) atTop (𝓝 d))
    (cf : Continuous f) (cg : Continuous g) (hq : ∀ k, f (data (q k)) = g (data (q k))) :
    f d = g d :=
  le_antisymm (limit_le h cf cg (fun k => (hq k).le)) (limit_le h cg cf (fun k => (hq k).ge))

theorem continuous_dot {X : Type*} [TopologicalSpace X] {u v : X → Vec3}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => dot3 (u x) (v x)) := by
  unfold dot3
  fun_prop

theorem continuity_orientation (s : Bool) (i : Fin n) :
    Continuous (fun d : Trace n => orientation d s i) := by
  unfold orientation det3 dot3 cross3
  fun_prop

theorem weak_limit (ho : ∀ k, OpenPrism (q k))
    (h : Tendsto (fun k => data (q k)) atTop (𝓝 d)) : Weak d := by
  refine ⟨(ho 0).hn,?_,?_,?_,?_⟩
  · intro j
    exact limit_eq (f:=fun e => dot3 (e.1 j) (e.1 j)) (g:=fun _ => 1) h
      (continuous_dot (by fun_prop) (by fun_prop)) continuous_const (fun k => (ho k).unit j)
  · intro s i
    exact limit_le (f:=fun _ => 0) h continuous_const (continuity_orientation s i)
      (fun k => ((ho k).orient s i).le)
  · intro s i j
    exact limit_le (f:=fun e => dot3 (e.1 j) (e.2.2 s i)) (g:=fun e => e.2.1 j) h
      (continuous_dot (by fun_prop) (by fun_prop)) (by fun_prop) (fun k => vertex_inside (ho k) s i j)
  · intro s i j hj
    exact limit_eq (f:=fun e => dot3 (e.1 j) (e.2.2 s i)) (g:=fun e => e.2.1 j) h
      (continuous_dot (by fun_prop) (by fun_prop)) (by fun_prop) (fun k => Basic.at_face (ho k) s i j hj)

theorem content_limit (ho : ∀ k, OpenPrism (q k)) (hv : ∀ k, volume (q k) = 1)
    (h : Tendsto (fun k => data (q k)) atTop (𝓝 d)) (z : Vec3) :
    signedContent (ho 0).hn d.2.2 z = 6 := by
  apply limit_eq (g:=fun _ => 6) h (continuity_content (ho 0).hn z) continuous_const
  intro k
  change signedContent (ho k).hn (vertex (q k)) z = 6
  rw [content_eq (ho k),hv,mul_one]

theorem area_limit (hv : ∀ k, volume (q k) = 1)
    (h : Tendsto (fun k => data (q k)) atTop (𝓝 d))
    (hm : Tendsto (fun k => quotient (q k)) atTop (𝓝 (sInf (values n)))) :
    areaSum d ^ 3 = sInf (values n) := by
  have ha := ((continuity_area.tendsto d).comp h).pow 3
  refine tendsto_nhds_unique_of_eventuallyEq ha hm (Eventually.of_forall fun k => ?_)
  change areaSum (data (q k))^3 = quotient (q k)
  rw [areaSum_data,quotient,hv,one_pow,div_one]

theorem nonnegative_patch (ho : ∀ k, OpenPrism (q k))
    (h : Tendsto (fun k => data (q k)) atTop (𝓝 d)) (j : Face n) : 0 ≤ patch d j := by
  apply limit_le (f:=fun _ => 0) h continuous_const (continuity_patch j)
  intro k
  rw [patch_data]
  exact (area_pos (ho k) j).le

theorem content_nonflat (w : Weak d) (hc : ∀ z, signedContent w.hn d.2.2 z = 6) (j : Face n) :
    ∃ k : Bool × Fin n, dot3 (d.1 j) (corner d k) < d.2.1 j := by
  by_contra! h
  have e (k : Bool × Fin n) : dot3 (d.1 j) (corner d k) = d.2.1 j :=
    le_antisymm (w.feasible k.1 k.2 j) (h k)
  let i₀ : Fin n := ⟨0,lt_of_lt_of_le (by decide) w.hn⟩
  let z := corner d (true,i₀)
  have hz (l : Face n) (i : Fin (deg l)) : dot3 (d.1 j) (rimPoints d.2.2 l i-z) = 0 := by
    rw [dot_sub]
    exact sub_eq_zero.mpr ((e (loc l i)).trans (e (true,i₀)).symm)
  have h0 : signedContent w.hn d.2.2 z = 0 := by
    refine sum_eq_zero fun l _ => sum_eq_zero fun i _ => ?_
    rw [← normal_det (d.1 j) _ _ _ (w.unit j) (hz l (walk l i)),hz,hz]
    ring
  linarith only [h0,hc z]

theorem has_strict_point (w : Weak d) (hc : ∀ z, signedContent w.hn d.2.2 z = 6) :
    ∃ z : Vec3, ∀ j, dot3 (d.1 j) z < d.2.1 j := by
  let i : Fin n := ⟨0,lt_of_lt_of_le (by decide) w.hn⟩
  let : Nonempty (Bool × Fin n) := ⟨(true,i)⟩
  let m : ℝ := Fintype.card (Bool × Fin n)
  have hm : 0 < m := by
    unfold m
    exact_mod_cast Fintype.card_pos (α := Bool × Fin n)
  refine ⟨m⁻¹ • (∑ k, corner d k), fun j => ?_⟩
  obtain ⟨k,hk⟩ := content_nonflat w hc j
  have hs : (∑ a, dot3 (d.1 j) (corner d a)) < ∑ _ : Bool × Fin n, d.2.1 j :=
    sum_lt_sum (fun a _ => w.feasible a.1 a.2 j) ⟨k,mem_univ _,hk⟩
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  rw [dot_smul,dot_sum,inv_mul_lt_iff₀ hm]
  exact hs

end
end SteinitzPrism.Mesh.Closure
