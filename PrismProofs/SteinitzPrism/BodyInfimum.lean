module

public import PrismProofs.SteinitzPrism.IntrinsicArea
public import PrismProofs.SteinitzPrism.Unoriented

@[expose] public section

/-! A prism is now a set. Incidence is used only for membership of the
class. The quotient uses the same two functions on open and limit bodies. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Tiling Filter Topology Metric
variable {n : ℕ} {K : Set Vec3} {P : Planes n} {d : Trace n}

def PrismBody (n : ℕ) (K : Set Vec3) :=
  ∃ d : Trace n, Incidence d ∧ body (planes d) = K

def bodyValues (n : ℕ) := {r : ℝ | ∃ K, PrismBody n K ∧ bodyQuotient K = r}

theorem prism_body (hp : OpenPrism P) : PrismBody n (body P) := ⟨_,incidence_data hp,rfl⟩

theorem PrismBody.model (h : PrismBody n K) :
    ∃ P : Planes n, OpenPrism P ∧ body P = K := by
  obtain ⟨e,he,rfl⟩ := h
  obtain ⟨Q,hq,hb,_⟩ := he.represent
  exact ⟨Q,hq,hb⟩

theorem bodies_exact (n : ℕ) : bodyValues n = values n := by
  ext r
  constructor
  · rintro ⟨K,hK,rfl⟩
    obtain ⟨Q,hq,rfl⟩ := hK.model
    exact ⟨Q,hq,(open_ratio hq).symm⟩
  · rintro ⟨Q,hq,rfl⟩
    exact ⟨_,prism_body hq,open_ratio hq⟩

theorem body_exists (hn : 6 ≤ n) : ∃ K, PrismBody n K := by
  obtain ⟨Q,hQ⟩ := exists_prism hn
  exact ⟨_,prism_body hQ⟩

theorem PrismBody.improvement (h : PrismBody n K) (hn : 6 ≤ n) :
    IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    0 < surfaceArea K ∧ 0 < lebesgue.real K ∧
    sInf (bodyValues n) < bodyQuotient K ∧
    ∃ L, PrismBody n L ∧ bodyQuotient L < bodyQuotient K := by
  obtain ⟨Q,hq,rfl⟩ := h.model
  obtain ⟨R,hr,hi⟩ := strict_improvement hn Q hq
  rw [bodies_exact,open_surface hq,open_measure hq,open_ratio hq]
  exact ⟨by rw [body_eq hq]; exact hull_compact _,convex_body _,(incidence_data hq).interior,
    hq.surface_pos,hq.volume_pos,steinitz_nonattainment hn Q hq,_,prism_body hr,
    (open_ratio hr).trans_lt hi⟩

def TowardsInfimum (n : ℕ) (A : ℕ → Set Vec3) :=
  (∀ k, PrismBody n (A k)) ∧ Tendsto (fun k => bodyQuotient (A k)) atTop (𝓝 (sInf (bodyValues n)))

theorem toward_exists (hn : 6 ≤ n) : ∃ A, TowardsInfimum n A := by
  obtain ⟨p,hp⟩ := minimizing_exists hn
  refine ⟨fun k => body (p k),fun k => prism_body (hp.1 k),?_⟩
  simp only [bodies_exact,fun k => open_ratio (hp.1 k)]
  exact hp.2

theorem TowardsInfimum.lift {A : ℕ → Set Vec3} (h : TowardsInfimum n A) :
    ∃ p : ℕ → Planes n, Approaches p ∧ ∀ k, body (p k) = A k := by
  choose p hp hb using fun k => (h.1 k).model
  refine ⟨p,⟨hp,?_⟩,hb⟩
  simp only [← bodies_exact,fun k => (open_ratio (hp k)).symm,hb]
  exact h.2

structure BoundaryBody (n : ℕ) (K : Set Vec3) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  full : (interior K).Nonempty
  volume_one : lebesgue.real K = 1
  area_pos : 0 < surfaceArea K
  minimum : bodyQuotient K = sInf (bodyValues n)
  excluded : ¬ PrismBody n K
  trace : ∃ d : Trace n, K = hull d ∧ Boundary d ∧ Geometric d ∧ Degenerates d

theorem body_boundary {p : ℕ → Planes n} (ho : ∀ k, OpenPrism (p k))
    (h : Tendsto (fun k => data (p k)) atTop (𝓝 d)) (hb : Boundary d) :
    BoundaryBody n (hull d) := by
  obtain ⟨z,hz⟩ := has_strict_point hb.weak hb.cones
  have hg := geometric_limit ho h (z:=z) hz
  refine ⟨hb.compact,hb.convex,hb.full_dimensional,hg.volume.trans hb.volume_one,
    hg.surface.symm ▸ hb.positive,?_,hb.no_incidence,⟨d,rfl,hb,hg,hb.singular⟩⟩
  rw [hg.ratio,bodies_exact]
  exact hb.infimal

end
end SteinitzPrism.Mesh.Closure
