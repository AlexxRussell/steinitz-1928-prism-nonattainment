module

public import PrismProofs.SteinitzPrism.Relabel
public import PrismProofs.SteinitzPrism.BodyLimit

@[expose] public section

/-! The isoperimetric problem with arbitrary names for the two caps
and no choice of orientation. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Filter Topology Metric
variable {n : ℕ} {P : Planes n} {d : Trace n} {u : ℕ → Trace n} {K : Set Vec3}

theorem hull_exchange (P : Planes n) : hull (data (exchange P)) = hull (data P) := by
  unfold hull
  congr 1
  ext x
  constructor
  · rintro ⟨⟨s,i⟩,rfl⟩
    exact ⟨(!s,i),rfl⟩
  · rintro ⟨⟨s,i⟩,rfl⟩
    refine ⟨(!s,i),?_⟩
    change vertex P (!(!s)) i = vertex P s i
    rw [Bool.not_not]

theorem Incidence.hull_eq (h : Incidence d) : body (planes d) = hull d := by
  rcases h.orientable with hp|hp
  · rw [body_eq hp,h.recover]
  · have hb := body_eq hp
    rw [body_exchange,hull_exchange,h.recover] at hb
    exact hb

theorem Incidence.interior (h : Incidence d) : (_root_.interior (body (planes d))).Nonempty := by
  obtain ⟨P,hp,he,_⟩ := h.represent
  obtain ⟨z,hz⟩ := SphereProof.interior hp
  rw [← he]
  exact body_interior (d:=data P) (z:=z) (fun j => sub_pos.mp (hz j))

def unsignedValues (n : ℕ) := {r : ℝ | ∃ d : Trace n, Incidence d ∧ unsignedRatio d = r}

theorem unsigned_ratio {P : Planes n} (h : OpenPrism P) : unsignedRatio (data P) = quotient P := by
  rw [unsignedRatio,(unsigned_data h).1,(unsigned_data h).2,quotient]

theorem Incidence.model (h : Incidence d) :
    ∃ P : Planes n, OpenPrism P ∧ body P = body (planes d) ∧
      volume P = unsignedVolume d ∧ quotient P = unsignedRatio d := by
  obtain ⟨P,hp,he,ha,hv⟩ := h.represent
  exact ⟨P,hp,he,hv,by rw [quotient,ha,hv,unsignedRatio]⟩

theorem spectrum (n : ℕ) : unsignedValues n = values n := by
  ext r
  constructor
  · rintro ⟨d,h,rfl⟩
    obtain ⟨P,hp,_,_,hr⟩ := h.model
    exact ⟨P,hp,hr⟩
  · rintro ⟨P,h,rfl⟩
    exact ⟨_,incidence_data h,unsigned_ratio h⟩

theorem Incidence.improve (h : Incidence d) (hn : 6 ≤ n) :
    0 < unsignedSurface d ∧ 0 < unsignedVolume d ∧
    sInf (unsignedValues n) < unsignedRatio d ∧
    ∃ e : Trace n, Incidence e ∧ unsignedRatio e < unsignedRatio d := by
  obtain ⟨P,hp,_,hs,hv⟩ := h.represent
  have hr : unsignedRatio d = quotient P := by rw [unsignedRatio,← hs,← hv,quotient]
  obtain ⟨Q,hq,hl⟩ := strict_improvement hn P hp
  rw [spectrum,hr,← hs,← hv]
  exact ⟨hp.surface_pos,hp.volume_pos,steinitz_nonattainment hn P hp,
    data Q,incidence_data hq,(unsigned_ratio hq).trans_lt hl⟩

def Minimizing (u : ℕ → Trace n) :=
  (∀ k, Incidence (u k)) ∧ Tendsto (fun k => unsignedRatio (u k)) atTop (𝓝 (sInf (unsignedValues n)))

theorem minimizing (hn : 6 ≤ n) : ∃ u : ℕ → Trace n, Minimizing u := by
  obtain ⟨p,hp⟩ := minimizing_exists hn
  refine ⟨fun k => data (p k),fun k => incidence_data (hp.1 k),?_⟩
  simp only [spectrum,fun k => unsigned_ratio (hp.1 k)]
  exact hp.2

theorem Minimizing.represent (h : Minimizing u) :
    ∃ p : ℕ → Planes n, Approaches p ∧ (∀ k, body (p k) = body (planes (u k))) ∧
      (∀ k, volume (p k) = unsignedVolume (u k)) ∧ ∀ k, quotient (p k) = unsignedRatio (u k) := by
  choose p hp hb hv hr using fun k => (h.1 k).model
  refine ⟨p,⟨hp,?_⟩,hb,hv,hr⟩
  simp only [hr,← spectrum]
  exact h.2

theorem Boundary.no_incidence {d : Trace n} (h : Boundary d) :
    ¬ ∃ e : Trace n, Incidence e ∧ body (planes e) = hull d := by
  rintro ⟨e,he,hk⟩
  obtain ⟨P,hp,hb,_⟩ := he.represent
  exact h.different_type ⟨P,hp,hb.trans hk⟩

theorem Minimizing.any_limit (h : Minimizing u) (hn : 6 ≤ n)
    (hv : ∀ k, unsignedVolume (u k) = 1) (hc : IsCompact K) (hne : K.Nonempty)
    (hh : Tendsto (fun k => hausdorffDist (body (planes (u k))) K) atTop (𝓝 0)) :
    (∃ d : Trace n, Boundary d ∧ K = hull d) ∧
      ¬ ∃ e : Trace n, Incidence e ∧ body (planes e) = K := by
  obtain ⟨p,hp,hb,hv',_⟩ := h.represent
  obtain ⟨d,hd,he⟩ := unit_body_limit hn hp (fun k => (hv' k).trans (hv k)) hc hne
    (by simp only [hb]; exact hh)
  rw [he]
  exact ⟨⟨d,hd,rfl⟩,hd.no_incidence⟩

end
end SteinitzPrism.Mesh.Closure
