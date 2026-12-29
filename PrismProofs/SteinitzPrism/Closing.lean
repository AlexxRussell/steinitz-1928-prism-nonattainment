module

public import PrismProofs.Verify
public import PrismProofs.SteinitzPrism.AllLabels

@[expose] public section

/-! Uniform separation and singularity in the labeling supplied by the user.
The hypotheses here give the planes and vertices before any cap exchange. -/

open SteinitzPrism SteinitzPrism.Mesh SteinitzPrism.Mesh.Closure

theorem Proof.steinitz_prism_margin (n : ℕ) (hn : 6 ≤ n) (ε : ℝ) (he : 0 < ε) :
    let V := (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)).real
    let I := fun K => Tiling.surfaceArea K ^ 3 / V K ^ 2
    let b := sInf {r : ℝ | ∃ K, (∃ d : Trace n, Incidence d ∧ body (planes d) = K) ∧ I K = r}
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Trace n, Incidence u → V (body (planes u)) = 1 →
      (∀ a b : Bool × Fin n, a ≠ b →
        ε ≤ dot3 (u.2.2 a.1 a.2 - u.2.2 b.1 b.2) (u.2.2 a.1 a.2 - u.2.2 b.1 b.2)) →
      (∀ s i, ε ≤ |det3 (u.1 (cap s)) (u.1 (side i)) (u.1 (side (succ i)))|) →
      b + δ ≤ I (body (planes u)) := by
  obtain ⟨δ,hδ,h⟩ := uniform_separation hn he
  exact ⟨δ,hδ,fun u hi hv ha hb => h u hi hv ⟨ha,hb⟩⟩


theorem Proof.steinitz_prism_labels (n : ℕ) (hn : 6 ≤ n) :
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
  intro V I b u c v hu hv hi hc hw
  have h : TowardsInfimum n (fun k => body (planes (u k))) :=
    ⟨fun k => ⟨u k,hu k,rfl⟩,hi⟩
  exact h.any_label_limit hn hv u hu (fun k => rfl) c v hc hw
