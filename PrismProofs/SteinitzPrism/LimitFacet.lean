module

public import PrismProofs.SteinitzPrism.LimitHull

@[expose] public section

/-! A full prism cannot be represented by the same number of supporting
planes with one of its facets missing. Each facet has a point where only
its own constraint is tight. A second presentation must include that very
unit normal and support. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open SphereProof Filter Topology
variable {n : ℕ} {P Q : Planes n} {x : Vec3}

theorem slack_step (a v : Vec3) {r : ℝ} (h : dot3 a x < r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dot3 a (x+t • v) < r := by
  have c : Continuous (fun t : ℝ => dot3 a (x+t • v)) :=
    continuous_dot continuous_const (by fun_prop)
  exact (c.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually_lt
    (tendsto_const_nhds (x:=r)) (by simpa using h)

theorem single_active (h : OpenPrism P) (j : Face n) :
    ∃ x, On P j x ∧ ∀ k, k ≠ j → dot3 (P.normal k) x < P.level k := by
  let b := loc j (start h.hn j)
  let a : Lvl n := fun k => if k = j then 0 else -1
  let v := V P a b.1 b.2
  let z := vertex P b.1 b.2
  have hv (k : Face n) (hk : incident b.1 b.2 k) : dot3 (P.normal k) v = a k :=
    V_eq h a b.1 b.2 k hk
  have hz (k : Face n) (hk : incident b.1 b.2 k) : dot3 (P.normal k) z = P.level k :=
    Basic.at_face h b.1 b.2 k hk
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, k ≠ j → dot3 (P.normal k) (z+t • v) < P.level k := by
    apply eventually_all.mpr
    intro k
    by_cases he : k = j
    · exact Eventually.of_forall fun _ hne => (hne he).elim
    by_cases hk : incident b.1 b.2 k
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro _
      rw [dot_add,dot_smul,hz k hk,hv k hk,show a k = -1 from ite_eq_right he]
      have hp : 0 < t := ht
      linarith only [hp]
    · exact (slack_step (x:=z) _ v (h.strict _ _ k hk)).mono fun _ ht _ => ht
  obtain ⟨t,ht⟩ := hh.exists
  have hb : incident b.1 b.2 j := at_face j _
  have hj : dot3 (P.normal j) (z+t • v) = P.level j := by
    rw [dot_add,dot_smul,hz j hb,hv j hb,show a j = 0 from ite_eq_left rfl,mul_zero,add_zero]
  refine ⟨z+t • v,⟨?_,hj⟩,ht⟩
  intro k
  by_cases he : k = j
  · exact he.symm ▸ hj.le
  · exact (ht _ he).le

theorem step_inside (hx : Inside P x) (v : Vec3)
    (h : ∀ j, dot3 (P.normal j) x = P.level j → dot3 (P.normal j) v ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ Inside P (x+t • v) := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, dot3 (P.normal j) (x+t • v) ≤ P.level j := by
    apply eventually_all.mpr
    intro j
    rcases (hx j).lt_or_eq with hj|hj
    · exact (slack_step _ v hj).mono (fun _ ht => ht.le)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h0 : 0 < t := ht
      rw [dot_add,dot_smul,hj]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos h0.le (h j hj))
  exact (Eventually.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin) h1).exists

theorem has_active (h : OpenPrism P) (hb : body P = body Q) {j : Face n} (hx : On P j x) :
    ∃ k, dot3 (Q.normal k) x = Q.level k := by
  by_contra! hn
  have hq : x ∈ body Q := hb ▸ (show x ∈ body P from hx.1)
  obtain ⟨t,ht,hv⟩ := step_inside (P:=Q) hq (P.normal j) (fun k hk => (hn k hk).elim)
  have he : x+t • P.normal j ∈ body P := by rw [hb]; exact hv
  have hm := he j
  rw [dot_add,dot_smul,h.unit,hx.2] at hm
  linarith only [ht,hm]

theorem unit_strict {a b : Vec3} (ha : dot3 a a = 1) (hb : dot3 b b = 1) (h : a ≠ b) :
    dot3 a b < 1 := by
  by_contra! h1
  apply h
  unfold dot3 at ha hb h1
  have e : (a.1-b.1)^2 + (a.2.1-b.2.1)^2 + (a.2.2-b.2.2)^2 ≤ 0 := by
    nlinarith only [ha,hb,h1]
  have h2 := sq_nonneg (a.1-b.1)
  have h3 := sq_nonneg (a.2.1-b.2.1)
  have h4 := sq_nonneg (a.2.2-b.2.2)
  ext <;> nlinarith only [e,h2,h3,h4]

theorem active_match (h : OpenPrism P) (hb : body P = body Q)
    (hu : ∀ k, dot3 (Q.normal k) (Q.normal k) = 1) (j : Face n) :
    ∃ k, Q.normal k = P.normal j ∧ Q.level k = P.level j := by
  obtain ⟨x,hx,hx'⟩ := single_active h j
  obtain ⟨k,hk⟩ := has_active h hb hx
  have hh : Q.normal k = P.normal j := by
    by_contra hne
    have h1 := unit_strict (hu k) (h.unit j) hne
    let v := Q.normal k-P.normal j
    have hv : dot3 (P.normal j) v < 0 := by
      unfold v
      rw [dot_sub,h.unit,Basic.dot_symm]
      exact sub_neg.mpr h1
    have hw : 0 < dot3 (Q.normal k) v := by
      unfold v
      rw [dot_sub,hu]
      exact sub_pos.mpr h1
    have valid (l : Face n) (hl : dot3 (P.normal l) x = P.level l) :
        dot3 (P.normal l) v ≤ 0 := by
      by_cases eq : l = j
      · exact eq.symm ▸ hv.le
      · exact ((hx' l eq).ne hl).elim
    obtain ⟨t,ht,ht'⟩ := step_inside hx.1 v valid
    have hq : x+t • v ∈ body Q := by rw [← hb]; exact ht'
    have hm := hq k
    rw [dot_add,dot_smul,hk] at hm
    linarith only [hm,mul_pos ht hw]
  exact ⟨k,hh,by rw [← hk,hh,hx.2]⟩

theorem presentation (h : OpenPrism P) (hb : body P = body Q)
    (hu : ∀ k, dot3 (Q.normal k) (Q.normal k) = 1) :
    ∃ a : Face n → Face n, Function.Bijective a ∧
      ∀ j, Q.normal (a j) = P.normal j ∧ Q.level (a j) = P.level j := by
  choose a ha using active_match h hb hu
  refine ⟨a,Finite.injective_iff_bijective.mp ?_,ha⟩
  intro j k he
  obtain ⟨x,hx,hx'⟩ := single_active h j
  by_contra hn
  have hk := hx' k (Ne.symm hn)
  rw [← (ha k).1,← he,(ha j).1,hx.2,← (ha k).2,← he,(ha j).2] at hk
  exact lt_irrefl _ hk

end
end SteinitzPrism.Mesh.Closure
