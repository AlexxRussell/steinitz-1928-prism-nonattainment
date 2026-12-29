module

public import PrismProofs.SteinitzPrism.BodyConclusion

@[expose] public section

/-! Uniform separation of a closed family of nondegenerate configurations
from the infimum. Both corner distances and determinants are measured
on the supplied labels, without a prescribed orientation. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open SphereProof Tiling Filter Topology
variable {n : ℕ} {d : Trace n} {ε : ℝ} {P Q : Planes n}

def separationSq (d : Trace n) (a b : Bool × Fin n) :=
  dot3 (corner d a - corner d b) (corner d a - corner d b)

structure SeparatedAt (d : Trace n) (ε : ℝ) : Prop where
  vertices : ∀ a b : Bool × Fin n, a ≠ b → ε ≤ separationSq d a b
  normals : ∀ s i, ε ≤ |Incidence.triple d s i|

theorem SeparatedAt.distinct (hs : SeparatedAt d ε) (he : 0 < ε) : ¬Degenerates d := by
  rintro (⟨a,b,h,hab⟩|⟨s,i,ht⟩)
  · have h' := hs.vertices a b h
    rw [separationSq,hab,sub_self] at h'
    exact he.not_ge (by simpa [dot3] using h')
  · have h' := hs.normals s i
    rw [Incidence.triple,ht,abs_zero] at h'
    exact he.not_ge h'

theorem SeparatedAt.exchange_caps (hs : SeparatedAt (data P) ε) :
    SeparatedAt (data (exchange P)) ε := by
  refine ⟨?_,fun s i => hs.normals (!s) i⟩
  intro a b hab
  apply hs.vertices (!a.1,a.2) (!b.1,b.2)
  intro h
  apply hab
  simpa using (congrArg (fun p : Bool × Fin n => (!p.1,p.2)) h)

theorem SeparatedAt.orient (hs : SeparatedAt d ε) (hi : Incidence d) :
    ∃ P : Planes n, OpenPrism P ∧ body P = body (planes d) ∧ SeparatedAt (data P) ε := by
  have hs' : SeparatedAt (data (planes d)) ε := hi.recover.symm ▸ hs
  rcases hi.orientable with hp|hp
  · exact ⟨_,hp,rfl,hs'⟩
  · exact ⟨_,hp,body_exchange _,hs'.exchange_caps⟩

theorem SeparatedAt.centered (hs : SeparatedAt (data P) ε) (hp : OpenPrism P)
    (hv : volume P = 1) (hc : UnitCopy P Q) : SeparatedAt (data Q) ε := by
  obtain ⟨t,ht,z,rfl⟩ := hc.similarity
  have he := hc.unitVol
  rw [volume_moved hp,hv,mul_one] at he
  have h1 : t = 1 := by
    rcases lt_trichotomy t 1 with h|h|h
    · have h2 := pow_lt_pow_left₀ h ht.le (show 3 ≠ 0 by decide)
      rw [he, one_pow] at h2
      exact (lt_irrefl _ h2).elim
    · exact h
    · have h2 := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 1) (show 3 ≠ 0 by decide)
      rw [he, one_pow] at h2
      exact (lt_irrefl _ h2).elim
  subst t
  refine ⟨?_,hs.normals⟩
  intro a b hab
  simpa only [separationSq,corner,data,vertex_moved hp,one_smul,add_sub_add_right_eq_sub]
    using hs.vertices a b hab

theorem continuity_sep (a b : Bool × Fin n) :
    Continuous (fun d : Trace n => separationSq d a b) := by
  unfold separationSq corner dot3
  fun_prop

theorem continuity_triple (s : Bool) (i : Fin n) :
    Continuous (fun d : Trace n => |Incidence.triple d s i|) := by
  unfold Incidence.triple det3 dot3 cross3
  fun_prop

theorem separated_limit {p : ℕ → Planes n} (hs : ∀ k, SeparatedAt (data (p k)) ε)
    (hd : Tendsto (fun k => data (p k)) atTop (𝓝 d)) : SeparatedAt d ε :=
  ⟨fun a b hab => limit_le hd (continuous_const (y:=ε)) (continuity_sep a b)
     (fun k => (hs k).vertices a b hab),
   fun s i => limit_le hd (continuous_const (y:=ε)) (continuity_triple s i)
     (fun k => (hs k).normals s i)⟩

theorem no_separated_sequence {p : ℕ → Planes n} (hn : 6 ≤ n) (he : 0 < ε)
    (hp : Approaches p) (hv : ∀ k, volume (p k) = 1)
    (hs : ∀ k, SeparatedAt (data (p k)) ε) : False := by
  obtain ⟨q,φ,d,hq,_,hd,hb,_⟩ := normalized_boundary hn hp
  have hs' (k : ℕ) := (hs (φ k)).centered (hp.1 (φ k)) (hv (φ k)) (hq (φ k))
  exact (separated_limit (p:=q ∘ φ) hs' hd).distinct he hb.singular

theorem uniform_separation (hn : 6 ≤ n) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Trace n, Incidence u → lebesgue.real (body (planes u)) = 1 →
      SeparatedAt u ε → sInf (bodyValues n) + δ ≤ bodyQuotient (body (planes u)) := by
  by_contra! h
  have bad (k : ℕ) : ∃ P : Planes n, OpenPrism P ∧ volume P = 1 ∧
      SeparatedAt (data P) ε ∧ quotient P < sInf (values n) + 1/((k:ℝ)+1) := by
    obtain ⟨u,hu,hv,hs,hb⟩ := h (1/((k:ℝ)+1)) (by positivity)
    obtain ⟨P,hp,heq,hs'⟩ := hs.orient hu
    rw [← heq,open_measure hp] at hv
    rw [← heq,open_ratio hp,bodies_exact] at hb
    exact ⟨P,hp,hv,hs',hb⟩
  choose p hp hv hs hb using bad
  have hlim : Tendsto (fun k : ℕ => sInf (values n) + 1/((k:ℝ)+1)) atTop (𝓝 (sInf (values n))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=sInf (values n))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hq : Tendsto (fun k => quotient (p k)) atTop (𝓝 (sInf (values n))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => (steinitz_nonattainment hn (p k) (hp k)).le) (fun k => (hb k).le)
  exact no_separated_sequence hn he ⟨hp,hq⟩ hv hs

end
end SteinitzPrism.Mesh.Closure
