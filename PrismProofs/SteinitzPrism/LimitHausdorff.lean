module

public import PrismProofs.SteinitzPrism.LimitHull
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Filter Topology Metric
variable {n : ℕ} {d e : Trace n} {q : ℕ → Planes n}

theorem near_hull {r : ℝ} (hne : ∀ k, dist (corner d k) (corner e k) ≤ r) :
    ∀ x ∈ hull d, ∃ y ∈ hull e, dist x y ≤ r := by
  let S := {x | ∃ y ∈ hull e, dist x y ≤ r}
  have hc : Convex ℝ S := by
    rintro x ⟨u,hu,hx⟩ y ⟨v,hv,hy⟩ a b ha hb he
    refine ⟨a • u+b • v,convex_convexHull ℝ _ hu hv ha hb he,?_⟩
    have h1 : x-u ∈ closedBall (0 : Vec3) r := by
      rwa [mem_closedBall,dist_zero_right,← dist_eq_norm]
    have h2 : y-v ∈ closedBall (0 : Vec3) r := by
      rwa [mem_closedBall,dist_zero_right,← dist_eq_norm]
    have h3 := convex_closedBall (0 : Vec3) r h1 h2 ha hb he
    rw [mem_closedBall,dist_zero_right,smul_sub,smul_sub,sub_add_sub_comm,← dist_eq_norm] at h3
    exact h3
  have hs : Set.range (corner d) ⊆ S := by
    rintro _ ⟨k,rfl⟩
    exact ⟨corner e k,corner_mem e k,hne k⟩
  exact fun _ hx => convexHull_min hs hc hx

theorem dist_hulls {r : ℝ} (hr : 0 ≤ r) (hne : ∀ k, dist (corner d k) (corner e k) ≤ r) :
    hausdorffDist (hull d) (hull e) ≤ r :=
  hausdorffDist_le_of_mem_dist hr (near_hull hne)
    (near_hull (fun k => (dist_comm _ _).trans_le (hne k)))

theorem converge_hulls (h : Tendsto (fun k => data (q k)) atTop (𝓝 d)) :
    Tendsto (fun k => hausdorffDist (hull (data (q k))) (hull d)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hδ := half_pos he
  have hnear : ∀ᶠ k in atTop, ∀ i, dist (corner (data (q k)) i) (corner d i) ≤ ε/2 := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun z : Trace n => corner z i) := by unfold corner; fun_prop
    exact (Metric.tendsto_nhds.mp ((hc.tendsto d).comp h) _ hδ).mono (fun _ h' => h'.le)
  filter_upwards [hnear] with k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  exact (dist_hulls hδ.le hk).trans_lt (half_lt_self he)

theorem converge_bodies (ho : ∀ k, OpenPrism (q k))
    (h : Tendsto (fun k => data (q k)) atTop (𝓝 d)) (hb : body (planes d) = hull d) :
    Tendsto (fun k => hausdorffDist (body (q k)) (body (planes d))) atTop (𝓝 0) := by
  simp only [hb,fun k => body_eq (ho k)]
  exact converge_hulls h

end
end SteinitzPrism.Mesh.Closure
