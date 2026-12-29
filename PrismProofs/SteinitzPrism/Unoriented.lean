module

public import PrismProofs.SteinitzPrism.Unsigned

@[expose] public section

/-! Volume normalization acts on the actual intersection of halfspaces. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Filter Topology Metric SphereProof
variable {n : ℕ} {P Q : Planes n} {d : Trace n} {u : ℕ → Trace n}

theorem moved_body (P : Planes n) {t : ℝ} (ht : 0 < t) (z : Vec3) :
    body (moved P t z) = (fun x => t • x + z) '' body P := by
  have test (x : Vec3) : t • x + z ∈ body (moved P t z) ↔ x ∈ body P := by
    change (∀ j, dot3 (P.normal j) (t • x + z) ≤ t * P.level j + dot3 (P.normal j) z) ↔
      (∀ j, dot3 (P.normal j) x ≤ P.level j)
    simp only [dot_add,dot_smul,add_le_add_iff_right,mul_le_mul_iff_right₀ ht]
  ext y
  constructor
  · intro hy
    let x := t⁻¹ • (y-z)
    have he : t • x + z = y := by unfold x; rw [smul_inv_smul₀ ht.ne',sub_add_cancel]
    exact ⟨x,(test x).mp (he.symm ▸ hy),he⟩
  · rintro ⟨x,hx,rfl⟩
    exact (test x).mpr hx

structure NormalizedCopy (d e : Trace n) : Prop where
  valid : Incidence e
  center : (0 : Vec3) ∈ body (planes e)
  anchor : ∃ i : Fin n, i.val = 0 ∧ e.2.2 true i = 0
  volume_one : unsignedVolume e = 1
  quotient_eq : unsignedRatio e = unsignedRatio d
  copy : ∃ t : ℝ, 0 < t ∧ ∃ z : Vec3,
    body (planes e) = (fun x => t • x + z) '' body (planes d)

theorem copy_data (h : UnitCopy P Q) (hb : body P = body (planes d))
    (hr : quotient P = unsignedRatio d) : NormalizedCopy d (data Q) := by
  refine ⟨incidence_data h.open_prism,h.center,h.anchor,((unsigned_data h.open_prism).2.trans h.unitVol),
    (unsigned_ratio h.open_prism).trans (h.ratio.trans hr),?_⟩
  obtain ⟨t,ht,z,rfl⟩ := h.similarity
  exact ⟨t,ht,z,(moved_body P ht z).trans (congrArg (Set.image (fun x => t • x + z)) hb)⟩

theorem Minimizing.compactness (h : Minimizing u) (hn : 6 ≤ n) :
    ∃ (v : ℕ → Trace n) (φ : ℕ → ℕ) (d : Trace n),
      (∀ k, NormalizedCopy (u k) (v k)) ∧ StrictMono φ ∧
      Tendsto (fun k => v (φ k)) atTop (𝓝 d) ∧ Boundary d ∧
      Tendsto (fun k => hausdorffDist (body (planes (v (φ k)))) (hull d)) atTop (𝓝 0) ∧
      ¬ ∃ e : Trace n, Incidence e ∧ body (planes e) = hull d := by
  obtain ⟨p,hp,hb,_,hr⟩ := h.represent
  obtain ⟨q,φ,d,hq,hφ,hd,hk,hh⟩ := normalized_boundary hn hp
  exact ⟨fun k => data (q k),φ,d,fun k => copy_data (hq k) (hb k) (hr k),
    hφ,hd,hk,hh,hk.no_incidence⟩

theorem unsigned_realization (hn : 6 ≤ n) : ∃ d : Trace n, Incidence d := by
  obtain ⟨P,hP⟩ := exists_prism hn
  exact ⟨data P,incidence_data hP⟩

end
end SteinitzPrism.Mesh.Closure
