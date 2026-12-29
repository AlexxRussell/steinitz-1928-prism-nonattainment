module

public import PrismProofs.SteinitzPrism.Uniform

@[expose] public section

/-! The conclusion applies to every labeling of every term. Convergence
of the support numbers is unnecessary. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open SphereProof Tiling Filter Topology
variable {n : ℕ} {d : Trace n} {ε : ℝ} {A : ℕ → Set Vec3}

theorem TowardsInfimum.no_uniform_margin (h : TowardsInfimum n A) (hn : 6 ≤ n)
    (hv : ∀ k, lebesgue.real (A k) = 1) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ u : Trace n, Incidence u → body (planes u) = A k → ¬SeparatedAt u ε := by
  obtain ⟨δ,hδ,gap⟩ := uniform_separation hn he
  filter_upwards [h.2.eventually (gt_mem_nhds (lt_add_of_pos_right (sInf (bodyValues n)) hδ))]
    with k hk
  intro u hu heq hs
  have hm := gap u hu (heq.symm ▸ hv k) hs
  rw [heq] at hm
  exact not_lt.mpr hm hk

private theorem pos_length (v : Vec3) (hne : v ≠ 0) : 0 < dot3 v v := by
  by_contra! h
  apply hne
  unfold dot3 at h
  have h₁ := mul_self_nonneg v.1
  have h₂ := mul_self_nonneg v.2.1
  have h₃ := mul_self_nonneg v.2.2
  ext <;> apply mul_self_eq_zero.mp <;> linarith

theorem margin_nearby (hg : ¬Degenerates d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ v in 𝓝 d, SeparatedAt v ε := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a b : Bool × Fin n,
      a ≠ b → ε < separationSq d a b := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => (h hab).elim
    have hne : corner d a ≠ corner d b := fun h => hg (Or.inl ⟨a,b,hab,h⟩)
    have hl : 0 < separationSq d a b := pos_length _ (sub_ne_zero.mpr hne)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with ε he
    exact fun _ => he
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s i, ε < |Incidence.triple d s i| := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun i => ?_
    have ht : Incidence.triple d s i ≠ 0 := fun h => hg (Or.inr ⟨s,i,h⟩)
    exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (abs_pos.mpr ht))
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,he,ha,hb⟩ := (h3.and (h1.and h2)).exists
  have va : ∀ᶠ v in 𝓝 d, ∀ a b : Bool × Fin n,
      a ≠ b → ε ≤ separationSq v a b := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => (h hab).elim
    filter_upwards [((continuity_sep a b).tendsto d).eventually
      (lt_mem_nhds (ha a b hab))] with v hv
    exact fun _ => le_of_lt hv
  have vb : ∀ᶠ v in 𝓝 d, ∀ s i, ε ≤ |Incidence.triple v s i| := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun i => ?_
    filter_upwards [((continuity_triple s i).tendsto d).eventually
      (lt_mem_nhds (hb s i))] with v hv
    exact le_of_lt hv
  refine ⟨ε,he,?_⟩
  filter_upwards [va,vb] with v ha' hb'
  exact ⟨ha',hb'⟩

/-- Only the first and last components enter the two margin tests. -/
def eraseLevels (u : Trace n) : Trace n := (u.1,0,u.2.2)

theorem TowardsInfimum.any_label_limit (h : TowardsInfimum n A) (hn : 6 ≤ n)
    (hv : ∀ k, lebesgue.real (A k) = 1) (u : ℕ → Trace n)
    (hu : ∀ k, Incidence (u k)) (hb : ∀ k, body (planes (u k)) = A k)
    (c : Face n → Vec3) (v : Bool → Fin n → Vec3)
    (hc : Tendsto (fun k => (u k).1) atTop (𝓝 c))
    (hw : Tendsto (fun k => (u k).2.2) atTop (𝓝 v)) :
    (∃ a b : Bool × Fin n, a ≠ b ∧ v a.1 a.2 = v b.1 b.2) ∨
    ∃ (s : Bool) (i : Fin n), det3 (c (cap s)) (c (side i)) (c (side (succ i))) = 0 := by
  change Degenerates (n:=n) (c,0,v)
  by_contra hg
  obtain ⟨ε,he,hm⟩ := margin_nearby hg
  have hl : Tendsto (fun k => eraseLevels (u k)) atTop (𝓝 (c,0,v)) :=
    hc.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hw)
  obtain ⟨k,hs,hk⟩ := ((hl.eventually hm).and (h.no_uniform_margin hn hv he)).exists
  exact hk (u k) (hu k) (hb k) ⟨hs.vertices,hs.normals⟩

end
end SteinitzPrism.Mesh.Closure
