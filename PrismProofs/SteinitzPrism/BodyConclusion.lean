module

public import PrismProofs.SteinitzPrism.BodyInfimum

@[expose] public section

namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Tiling Filter Topology Metric
variable {n : ℕ} {K L : Set Vec3} {A : ℕ → Set Vec3} {P Q : Planes n}

/-- Unit-volume normalization, with a marked corner at the origin. -/
structure ScaledCopy (n : ℕ) (K L : Set Vec3) : Prop where
  similarity : ∃ r : ℝ, 0 < r ∧ ∃ z : Vec3, L = (fun x => r • x + z) '' K
  valid : PrismBody n L
  marked : ∃ d : Trace n, Incidence d ∧ body (planes d) = L ∧ ∃ i : Fin n, i.val = 0 ∧ d.2.2 true i = 0
  volume_one : lebesgue.real L = 1
  unchanged : bodyQuotient L = bodyQuotient K

theorem scaled (hp : OpenPrism P) (h : UnitCopy P Q) : ScaledCopy n (body P) (body Q) := by
  refine ⟨?_,prism_body h.open_prism,⟨_,incidence_data h.open_prism,rfl,h.anchor⟩,
    (open_measure h.open_prism).trans h.unitVol,?_⟩
  · obtain ⟨r,hr,z,rfl⟩ := h.similarity
    exact ⟨r,hr,z,moved_body _ hr _⟩
  · rw [open_ratio h.open_prism,open_ratio hp,h.ratio]

theorem TowardsInfimum.normalization (h : TowardsInfimum n A) (hn : 6 ≤ n) :
    ∃ (B : ℕ → Set Vec3) (φ : ℕ → ℕ) (K : Set Vec3),
      (∀ k, ScaledCopy n (A k) (B k)) ∧ StrictMono φ ∧ BoundaryBody n K ∧
      Tendsto (fun k => hausdorffDist (B (φ k)) K) atTop (𝓝 0) := by
  obtain ⟨p,hp,he⟩ := h.lift
  obtain ⟨q,φ,d,hq,hφ,hd,hb,hh⟩ := normalized_boundary hn hp
  exact ⟨fun k => body (q k),φ,hull d,fun k => (he k) ▸ scaled (hp.1 k) (hq k),hφ,
    body_boundary (p:=q ∘ φ) (fun k => (hq (φ k)).open_prism) hd hb,hh⟩

theorem TowardsInfimum.limit (h : TowardsInfimum n A) (hn : 6 ≤ n)
    (hv : ∀ k, lebesgue.real (A k) = 1) (hc : IsCompact K) (hne : K.Nonempty)
    (hh : Tendsto (fun k => hausdorffDist (A k) K) atTop (𝓝 0)) : BoundaryBody n K := by
  obtain ⟨p,hp,he⟩ := h.lift
  have hdist : Tendsto (fun k => hausdorffDist (body (p k)) K) atTop (𝓝 0) := by
    simpa only [he] using hh
  have hv' (k) : volume (p k) = 1 := by rw [← open_measure (hp.1 k),he,hv]
  obtain ⟨φ,d,hφ,hd⟩ := near_data hp.1 hc hne hdist
  have hg := hp.subseq hφ
  obtain ⟨hb,hk⟩ := limit_boundary hn hg (fun k => hv' (φ k)) hd
  have heq := compact_limit_unique hg.1 hc hne (hdist.comp hφ.tendsto_atTop) hb hk
  rw [heq]
  exact body_boundary hg.1 hd hb

theorem exists_boundary (hn : 6 ≤ n) : ∃ K, BoundaryBody n K := by
  obtain ⟨_,h⟩ := toward_exists hn
  obtain ⟨_,_,K,_,_,hk,_⟩ := h.normalization hn
  exact ⟨K,hk⟩

theorem positive_infimum (hn : 6 ≤ n) : 0 < sInf (bodyValues n) := by
  obtain ⟨K,hk⟩ := exists_boundary hn
  rw [← hk.minimum,bodyQuotient,hk.volume_one,one_pow,div_one]
  exact pow_pos hk.area_pos _

end
end SteinitzPrism.Mesh.Closure
