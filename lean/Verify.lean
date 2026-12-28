import SteinitzPrism.LimitConclusion
import SteinitzPrism.Unoriented
import SteinitzPrism.BodyConclusion

/-! Strict improvement and non-attainment in the entire open prism type.
The normals and support numbers of both caps are free variables. -/

open SteinitzPrism.Mesh

theorem steinitz_prism :
    ∀ (n : ℕ), 6 ≤ n →
      (∃ P : Planes n, OpenPrism P) ∧
      ∀ P : Planes n, OpenPrism P →
        0 < surface P ∧ 0 < volume P ∧
        sInf {r : ℝ | ∃ Q : Planes n, OpenPrism Q ∧ surface Q ^ 3 / volume Q ^ 2 = r} <
          surface P ^ 3 / volume P ^ 2 ∧
        ∃ Q : Planes n, OpenPrism Q ∧
          surface Q ^ 3 / volume Q ^ 2 < surface P ^ 3 / volume P ^ 2 := by
  intro n hn
  exact ⟨exists_prism hn, fun P hp => ⟨hp.surface_pos,hp.volume_pos,
    steinitz_nonattainment hn P hp, strict_improvement hn P hp⟩⟩

#print axioms steinitz_prism

open SteinitzPrism.Mesh.Closure Filter Topology

/-! Every minimizing sequence admits unit copies with a convergent
subsequence. Any convergent normalized sequence reaches the boundary,
even if the limiting body may be given a completely different labeling. -/
theorem steinitz_prism_boundary :
    ∀ (n : ℕ), 6 ≤ n →
      (∃ P : Planes n, OpenPrism P) ∧
      (∀ P : Planes n, OpenPrism P → 0 < surface P ∧ 0 < volume P ∧
        sInf (values n) < quotient P ∧
        ∃ Q : Planes n, OpenPrism Q ∧ quotient Q < quotient P) ∧
      (∃ p : ℕ → Planes n, Approaches p) ∧
      (∀ p : ℕ → Planes n, Approaches p →
        ∃ (q : ℕ → Planes n) (φ : ℕ → ℕ) (d : Trace n),
          (∀ k, UnitCopy (p k) (q k)) ∧ StrictMono φ ∧
          Tendsto (fun k => data (q (φ k))) atTop (𝓝 d) ∧ Boundary d ∧
          Tendsto (fun k => Metric.hausdorffDist (body (q (φ k))) (hull d)) atTop (𝓝 0)) ∧
      ∀ (p : ℕ → Planes n) (d : Trace n), Approaches p → (∀ k, volume (p k) = 1) →
        Tendsto (fun k => data (p k)) atTop (𝓝 d) →
        Boundary d ∧ (¬ ∃ P : Planes n, OpenPrism P ∧ body P = hull d) ∧
        Degenerates d ∧
        Tendsto (fun k => Metric.hausdorffDist (body (p k)) (hull d)) atTop (𝓝 0) := by
  intro n hn
  have h := steinitz_prism n hn
  refine ⟨h.1,h.2,minimizing_exists hn,fun _ hp => normalized_boundary hn hp,?_⟩
  intro p d hp hv hd
  obtain ⟨hb,he⟩ := limit_boundary hn hp hv hd
  exact ⟨hb,hb.different_type,hb.singular,he⟩

#print axioms steinitz_prism_boundary

/-- The six-sided rational prism serves as an exact strict comparison. -/
theorem steinitz_six_reference :
    OpenPrism q20Planes ∧
    surface q20Planes = 3 * volume q20Planes ∧
    volume q20Planes =
      (2365955438768416186138533499079509426536644438851540881 : ℝ) /
      342521940393138428476247647197013431019597633917165824 ∧
    3 * ((20059 / 10000 : ℝ) * volume q20Planes) ^ 2 < 24 ^ 2 := by
  rw [q20_volume]
  exact ⟨q20_open,q20_surface,SteinitzPrism.q20_volume_exact,SteinitzPrism.sharp_comparator.2.2⟩

#print axioms steinitz_six_reference

/-- An orientation-free formulation. Only incidence, strict slack and unit
facet normals are prescribed. A convergent sequence of normalized bodies
can be treated without any assumption that their labels converge. -/
theorem steinitz_prism_unoriented :
    ∀ n : ℕ, 6 ≤ n →
      (∃ d : Trace n, Incidence d) ∧
      (∀ d : Trace n, Incidence d →
        body (planes d) = hull d ∧ IsCompact (body (planes d)) ∧
        (interior (body (planes d))).Nonempty ∧
        0 < unsignedSurface d ∧ 0 < unsignedVolume d ∧
        sInf (unsignedValues n) < unsignedRatio d ∧
        ∃ e : Trace n, Incidence e ∧ unsignedRatio e < unsignedRatio d) ∧
      (∃ u : ℕ → Trace n, Minimizing u) ∧
      (∀ u : ℕ → Trace n, Minimizing u →
        ∃ (v : ℕ → Trace n) (φ : ℕ → ℕ) (d : Trace n),
          (∀ k, NormalizedCopy (u k) (v k)) ∧ StrictMono φ ∧
          Tendsto (fun k => v (φ k)) atTop (𝓝 d) ∧ Boundary d ∧
          Tendsto (fun k => Metric.hausdorffDist (body (planes (v (φ k)))) (hull d)) atTop (𝓝 0) ∧
          ¬ ∃ e : Trace n, Incidence e ∧ body (planes e) = hull d) ∧
      ∀ (u : ℕ → Trace n) (K : Set (ℝ × ℝ × ℝ)), Minimizing u →
        (∀ k, unsignedVolume (u k) = 1) → IsCompact K → K.Nonempty →
        Tendsto (fun k => Metric.hausdorffDist (body (planes (u k))) K) atTop (𝓝 0) →
        (∃ d : Trace n, Boundary d ∧ K = hull d) ∧
        ¬ ∃ e : Trace n, Incidence e ∧ body (planes e) = K := by
  intro n hn
  refine ⟨unsigned_realization hn,?_,minimizing hn,fun _ h => h.compactness hn,
    fun _ _ h hv hc he hh => h.any_limit hn hv hc he hh⟩
  intro d h
  exact ⟨h.hull_eq,h.hull_eq.symm ▸ hull_compact d,h.interior,h.improve hn⟩

#print axioms steinitz_prism_unoriented

open SteinitzPrism.Mesh.Closure.Tiling

/-- A body of a different combinatorial type, with the infimal quotient
computed on its actual boundary and solid. -/
def PrismLimit (n : ℕ) (K : Set (ℝ × ℝ × ℝ)) :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ lebesgue.real K = 1 ∧
  bodyQuotient K = sInf (bodyValues n) ∧ ¬ PrismBody n K ∧
  ∃ d : Trace n, K = hull d ∧ Boundary d ∧ Geometric d ∧ Degenerates d

private theorem prism_limit {n : ℕ} {K : Set (ℝ × ℝ × ℝ)} (h : BoundaryBody n K) :
    PrismLimit n K := ⟨h.compact,h.convex,h.full,h.volume_one,h.minimum,h.excluded,h.trace⟩

/-- Steinitz's prism question for convex bodies. The quotient uses
Lebesgue volume and surface area recovered from the supporting planes.
The caps have no parallelism, shape or orientation requirements. -/
theorem steinitz_prism_full :
    ∀ n : ℕ, 6 ≤ n →
    (∃ K, PrismBody n K) ∧ 0 < sInf (bodyValues n) ∧
    (∀ K, PrismBody n K → IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      0 < surfaceArea K ∧ 0 < lebesgue.real K ∧
      sInf (bodyValues n) < bodyQuotient K ∧
      ∃ L, PrismBody n L ∧ bodyQuotient L < bodyQuotient K) ∧
    (∃ A, TowardsInfimum n A) ∧
    (∀ A, TowardsInfimum n A →
      ∃ (B : ℕ → Set (ℝ × ℝ × ℝ)) (φ : ℕ → ℕ) (K : Set (ℝ × ℝ × ℝ)),
        (∀ k, ScaledCopy n (A k) (B k)) ∧ StrictMono φ ∧
        PrismLimit n K ∧ Tendsto (fun k => Metric.hausdorffDist (B (φ k)) K) atTop (𝓝 0)) ∧
    ∀ A K, TowardsInfimum n A → (∀ k, lebesgue.real (A k) = 1) → IsCompact K → K.Nonempty →
      Tendsto (fun k => Metric.hausdorffDist (A k) K) atTop (𝓝 0) → PrismLimit n K := by
  intro n hn
  refine ⟨body_exists hn,positive_infimum hn,fun _ h => h.improvement hn,toward_exists hn,?_,
    fun _ _ h hv hc he hh => prism_limit (h.limit hn hv hc he hh)⟩
  intro A h
  obtain ⟨B,φ,K,hB,hφ,hK,hh⟩ := h.normalization hn
  exact ⟨B,φ,K,hB,hφ,prism_limit hK,hh⟩

#print axioms steinitz_prism_full
