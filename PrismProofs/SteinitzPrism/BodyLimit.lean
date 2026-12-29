module

public import PrismProofs.SteinitzPrism.LimitConclusion

@[expose] public section

/-! Identification from convergence of compact bodies alone. We do not
assume the corner labels or the normals converge along the sequence. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open SphereProof Filter Topology Metric
variable {n : ℕ} {P : Planes n} {p : ℕ → Planes n} {K : Set Vec3}

theorem body_finite (h : OpenPrism P) (hc : IsCompact K) (hne : K.Nonempty) :
    hausdorffEDist (body P) K ≠ ⊤ := by
  rw [body_eq h]
  let k : Bool × Fin n := (true,⟨0,by have := h.hn; omega⟩)
  exact hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_,corner_mem (data P) k⟩ hne
    (hull_compact _).isBounded hc.isBounded

theorem data_bounded_by_body (h : OpenPrism P) {B : ℝ} (hb : 0 ≤ B)
    (hv : ∀ x ∈ body P, ‖x‖ ≤ B) : ‖data P‖ ≤ 1 + 3 * B := by
  have hr : 0 ≤ 1 + 3*B := by positivity
  have hx (s : Bool) (i : Fin n) : Small (vertex P s i) B := by
    have h' := hv _ (vertex_inside h s i)
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,Small] using h'
  simp only [data,Prod.norm_def,max_le_iff]
  simp only [pi_norm_le_iff_of_nonneg hr]
  refine ⟨fun j => (norm_small (small_of_unit (h.unit j))).trans (by linarith),?_,
    fun s i => (norm_small (hx s i)).trans (by linarith)⟩
  intro j
  let k := start h.hn j
  have hl : |dot3 (P.normal j) (point P j k)| ≤ 3*1*B :=
    (small_of_unit (h.unit j)).dot (hx _ _)
  change |dot3 (P.normal j) (X P j P.level k)| ≤ 3*1*B at hl
  rw [X_face h] at hl
  rw [Real.norm_eq_abs]
  linarith only [hl]

theorem near_data (hp : ∀ k, OpenPrism (p k)) (hc : IsCompact K) (hne : K.Nonempty)
    (hh : Tendsto (fun k => hausdorffDist (body (p k)) K) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (d : Trace n), StrictMono φ ∧
      Tendsto (fun k => data (p (φ k))) atTop (𝓝 d) := by
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : Vec3)
  let B := 1 + |R|
  let S := closedBall (0 : Trace n) (1+3*B)
  have hb : 0 ≤ B := by unfold B; positivity
  have he : ∀ᶠ k in atTop, data (p k) ∈ S := by
    filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with k hk
    rw [mem_closedBall,dist_zero_right]
    apply data_bounded_by_body (hp k) hb
    intro x hx
    obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hk (body_finite (hp k) hc hne)
    have hyr := mem_closedBall.mp (hR hy)
    rw [← dist_zero_right]
    exact (dist_triangle x y 0).trans (add_le_add hxy.le (hyr.trans (le_abs_self _)))
  have hs : IsCompact S := isCompact_closedBall _ _
  obtain ⟨d,_,φ,hφ,hd⟩ := hs.tendsto_subseq' he.frequently
  exact ⟨φ,d,hφ,hd⟩

theorem compact_limit_unique (hp : ∀ k, OpenPrism (p k)) (hc : IsCompact K)
    (hne : K.Nonempty) (hh : Tendsto (fun k => hausdorffDist (body (p k)) K) atTop (𝓝 0))
    {d : Trace n} (hb : Boundary d)
    (hd : Tendsto (fun k => hausdorffDist (body (p k)) (hull d)) atTop (𝓝 0)) :
    K = hull d := by
  have hn : (hull d).Nonempty := hb.full_dimensional.mono interior_subset
  apply (hc.isClosed.hausdorffDist_zero_iff_eq hb.compact.isClosed
    (hausdorffEDist_ne_top_of_nonempty_of_bounded hne hn hc.isBounded hb.compact.isBounded)).mp
  refine le_antisymm ?_ hausdorffDist_nonneg
  have ht := hh.add hd
  rw [add_zero] at ht
  apply ge_of_tendsto' ht
  intro k
  change hausdorffDist K (hull d) ≤ hausdorffDist (body (p k)) K +
    hausdorffDist (body (p k)) (hull d)
  rw [hausdorffDist_comm (s:=body (p k)) (t:=K)]
  exact hausdorffDist_triangle' (body_finite (hp k) hb.compact hn)

theorem unit_body_limit (hn : 6 ≤ n) (hp : Approaches p) (hv : ∀ k, volume (p k) = 1)
    (hc : IsCompact K) (hne : K.Nonempty)
    (hh : Tendsto (fun k => hausdorffDist (body (p k)) K) atTop (𝓝 0)) :
    ∃ d : Trace n, Boundary d ∧ K = hull d := by
  obtain ⟨φ,d,hφ,hd⟩ := near_data hp.1 hc hne hh
  have hg := hp.subseq hφ
  obtain ⟨hb,hk⟩ := limit_boundary hn hg (fun k => hv (φ k)) hd
  exact ⟨d,hb,compact_limit_unique hg.1 hc hne (hh.comp hφ.tendsto_atTop) hb hk⟩

end
end SteinitzPrism.Mesh.Closure
