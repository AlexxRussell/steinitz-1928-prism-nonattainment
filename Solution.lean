module

public import PrismProofs

@[expose] public section

noncomputable section

open SteinitzPrism SteinitzPrism.Mesh SteinitzPrism.Mesh.Closure
open SteinitzPrism.Mesh.Closure.Tiling Filter Topology

/-- A compact unit-volume polyhedron at the infimum, with a different
combinatorial type and a singular limiting configuration. -/
def BoundaryPolyhedron (n : ℕ) (K : Set Vec3) :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ lebesgue.real K = 1 ∧
  bodyQuotient K = sInf (bodyValues n) ∧ ¬ PrismBody n K ∧
  ∃ d : Trace n, K = hull d ∧ Weak d ∧ body (planes d) = hull d ∧ Degenerates d

private theorem atBoundary {n : ℕ} {K : Set Vec3} (h : PrismLimit n K) :
    BoundaryPolyhedron n K := by
  obtain ⟨hc,hv,hi,hu,hb,hp,d,he,hd,_,hs⟩ := h
  exact ⟨hc,hv,hi,hu,hb,hp,d,he,hd.weak,hd.exact_body,hs⟩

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
        BoundaryPolyhedron n K ∧ Tendsto (fun k => Metric.hausdorffDist (B (φ k)) K) atTop (𝓝 0)) ∧
    ∀ A K, TowardsInfimum n A → (∀ k, lebesgue.real (A k) = 1) → IsCompact K → K.Nonempty →
      Tendsto (fun k => Metric.hausdorffDist (A k) K) atTop (𝓝 0) → BoundaryPolyhedron n K := by
  intro n hn
  obtain ⟨a,b,c,d,e,f⟩ := Proof.steinitz_prism_full n hn
  refine ⟨a,b,c,d,?_,?_⟩
  · intro A h
    obtain ⟨B,φ,K,hB,hφ,hK,ht⟩ := e A h
    exact ⟨B,φ,K,hB,hφ,atBoundary hK,ht⟩
  · intro A K h hv hc he hh
    exact atBoundary (f A K h hv hc he hh)

theorem steinitz_prism_labels (n : ℕ) (hn : 6 ≤ n) :
    let V := (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)).real
    let I := fun K => Tiling.surfaceArea K ^ 3 / V K ^ 2
    let b := sInf {r : ℝ | ∃ K, (∃ d : Trace n, Incidence d ∧ body (planes d) = K) ∧ I K = r}
    ∀ (u : ℕ → Trace n) (c : Face n → Vec3) (v : Bool → Fin n → Vec3),
      (∀ k, Incidence (u k)) → (∀ k, V (body (planes (u k))) = 1) →
      Filter.Tendsto (fun k => I (body (planes (u k)))) Filter.atTop (nhds b) →
      Filter.Tendsto (fun k => (u k).1) Filter.atTop (nhds c) →
      Filter.Tendsto (fun k => (u k).2.2) Filter.atTop (nhds v) →
      (∃ a b : Bool × Fin n, a ≠ b ∧ v a.1 a.2 = v b.1 b.2) ∨
      ∃ (s : Bool) (i : Fin n), det3 (c (cap s)) (c (side i)) (c (side (succ i))) = 0 := by
  exact Proof.steinitz_prism_labels n hn

theorem steinitz_prism_margin (n : ℕ) (hn : 6 ≤ n) (ε : ℝ) (he : 0 < ε) :
    let V := (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)).real
    let I := fun K => Tiling.surfaceArea K ^ 3 / V K ^ 2
    let b := sInf {r : ℝ | ∃ K, (∃ d : Trace n, Incidence d ∧ body (planes d) = K) ∧ I K = r}
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Trace n, Incidence u → V (body (planes u)) = 1 →
      (∀ a b : Bool × Fin n, a ≠ b →
        ε ≤ dot3 (u.2.2 a.1 a.2 - u.2.2 b.1 b.2) (u.2.2 a.1 a.2 - u.2.2 b.1 b.2)) →
      (∀ s i, ε ≤ |det3 (u.1 (cap s)) (u.1 (side i)) (u.1 (side (succ i)))|) →
      b + δ ≤ I (body (planes u)) := by
  exact Proof.steinitz_prism_margin n hn ε he

#print axioms steinitz_prism_full
#print axioms steinitz_prism_labels
#print axioms steinitz_prism_margin
