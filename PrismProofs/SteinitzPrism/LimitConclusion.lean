module

public import PrismProofs.SteinitzPrism.LimitSequence
public import PrismProofs.SteinitzPrism.LimitMeasure
public import PrismProofs.SteinitzPrism.LimitHausdorff
public import PrismProofs.SteinitzPrism.LimitExclusion
public import PrismProofs.SteinitzPrism.Nonattainment

@[expose] public section

namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Filter Topology
variable {n : ℕ} {d : Trace n} {p q : ℕ → Planes n}

structure Boundary (d : Trace n) : Prop where
  weak : Weak d
  exact_body : body (planes d) = hull d
  compact : IsCompact (hull d)
  convex : Convex ℝ (hull d)
  full_dimensional : (interior (hull d)).Nonempty
  nonnegative : ∀ j b i, 0 ≤ triangularArea d j b i
  sum_areas : ∀ j b, ∑ i, triangularArea d j b i = patch d j
  positive : 0 < areaSum d
  volume_one : volumeSum d = 1
  cones : ∀ z, signedContent weak.hn d.2.2 z = 6
  infimal : areaSum d ^ 3 / volumeSum d ^ 2 = sInf (values n)
  singular : Degenerates d
  different_type : ¬ ∃ P : Planes n, OpenPrism P ∧ body P = hull d

theorem must_degenerate (hn : 6 ≤ n) (w : Weak d) (hv : volumeSum d = 1)
    (ha : areaSum d ^ 3 = sInf (values n)) : Degenerates d := by
  rcases w.classify with hd|⟨ho,he⟩
  · exact hd
  have hs := steinitz_nonattainment hn (planes d) ho
  rw [← he,volumeSum_data] at hv
  rw [← he,areaSum_data] at ha
  rw [quotient,hv,one_pow,div_one,ha] at hs
  exact (lt_irrefl _ hs).elim

theorem limit_boundary (hn : 6 ≤ n) (hp : Approaches p) (hv : ∀ k, volume (p k) = 1)
    (h : Tendsto (fun k => data (p k)) atTop (𝓝 d)) :
    Boundary d ∧ Tendsto (fun k => Metric.hausdorffDist (body (p k)) (hull d)) atTop (𝓝 0) := by
  have w := weak_limit hp.1 h
  have hc := content_limit hp.1 hv h
  obtain ⟨z,hz⟩ := has_strict_point w hc
  have hb := limit_body hp.1 h hz
  have hu := volume_limit hv h
  have ha := area_limit hv h hp.2
  have hd := must_degenerate hn w hu ha
  have hx := body_interior hz
  rw [hb] at hx
  refine ⟨⟨w,hb,hull_compact d,convex_convexHull ℝ _,hx,triangular_limit hp.1 h,
    triangular_total d,areaSum_pos hu (nonnegative_patch hp.1 h),hu,hc,?_,hd,
    no_presentation w hb hd⟩,?_⟩
  · rw [hu,one_pow,div_one,ha]
  · rw [← hb]
    exact converge_bodies hp.1 h hb

theorem normalized_boundary (hn : 6 ≤ n) (hp : Approaches p) :
    ∃ (q : ℕ → Planes n) (φ : ℕ → ℕ) (d : Trace n), (∀ k, UnitCopy (p k) (q k)) ∧
      StrictMono φ ∧ Tendsto (fun k => data (q (φ k))) atTop (𝓝 d) ∧
      Boundary d ∧ Tendsto (fun k => Metric.hausdorffDist (body (q (φ k))) (hull d)) atTop (𝓝 0) := by
  obtain ⟨q,d,φ,hq,hφ,h⟩ := subsequence hp
  exact ⟨q,φ,d,hq,hφ,h,limit_boundary hn ((normalized_approaches hp hq).subseq hφ)
    (fun k => (hq (φ k)).unitVol) h⟩

end
end SteinitzPrism.Mesh.Closure
