module

public import PrismProofs.SteinitzPrism.LimitCone

@[expose] public section

/-! Derive the orientation convention from unoriented vertex and facet
incidence data. The two endpoints of an edge relax opposite inequalities. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open SphereProof
variable {n : ℕ} {d : Trace n}

/-- The planes and the proposed corners are supplied independently. -/
structure Incidence (d : Trace n) : Prop where
  hn : 3 ≤ n
  unit : ∀ j, dot3 (d.1 j) (d.1 j) = 1
  tight : ∀ s i j, incident s i j → dot3 (d.1 j) (d.2.2 s i) = d.2.1 j
  slack : ∀ s i j, ¬ incident s i j → dot3 (d.1 j) (d.2.2 s i) < d.2.1 j

theorem incidence_data {P : Planes n} (h : OpenPrism P) : Incidence (data P) :=
  ⟨h.hn,h.unit,Basic.at_face h,h.strict⟩

namespace Incidence

def triple (d : Trace n) (s : Bool) (i : Fin n) :=
  det3 (d.1 (cap s)) (d.1 (side i)) (d.1 (side (succ i)))

private theorem normal_test (a b c e f : Vec3) (hu : dot3 c c = 1)
    (ha : dot3 a e < 0) (hb : dot3 b e = 0) (hc : dot3 c e = 0)
    (hf : dot3 b f < 0) (hg : dot3 c f = 0) :
    det3 a b c ≠ 0 := by
  have h := congrArg (dot3 (cross3 f c)) (decomp a b c e)
  have k : dot3 (cross3 f c) (cross3 b c) =
      dot3 b f * dot3 c c - dot3 c f * dot3 b c := by
    unfold dot3 cross3
    ring
  intro hz
  rw [hb,hc,zero_smul,zero_smul,add_zero,add_zero,dot_smul,dot_smul,k,hu,hg,
    zero_mul,sub_zero,mul_one,hz,zero_mul] at h
  exact (mul_pos_of_neg_of_neg ha hf).ne h

private theorem exchanged (a b c r e : Vec3)
    (ha : dot3 a e < 0) (hb : dot3 b e = 0) (hc : dot3 c e = 0)
    (hr : 0 < dot3 r e) : 0 < det3 a b c ↔ det3 r b c < 0 := by
  have h := congrArg (dot3 r) (decomp a b c e)
  rw [hb,hc,zero_smul,zero_smul,add_zero,add_zero,dot_smul,dot_smul,← det3] at h
  constructor
  · intro h1
    have h2 := mul_pos h1 hr
    rw [h] at h2
    exact neg_of_mul_pos_right h2 ha.le
  · intro h1
    have h2 := mul_pos_of_neg_of_neg ha h1
    rw [← h] at h2
    exact pos_of_mul_pos_left h2 hr.le

theorem across (h : Incidence d) (s : Bool) (i : Fin n) :
    let e := d.2.2 (!s) i - d.2.2 s i
    dot3 (d.1 (cap s)) e < 0 ∧ dot3 (d.1 (side i)) e = 0 ∧
    dot3 (d.1 (side (succ i))) e = 0 ∧ 0 < dot3 (d.1 (cap (!s))) e := by
  have h1 := h.slack (!s) i (cap s) (by cases s <;> simp [incident,cap,side])
  have h2 := h.slack s i (cap (!s)) (by cases s <;> simp [incident,cap,side])
  dsimp only
  rw [dot_sub,dot_sub,dot_sub,dot_sub,
    h.tight s i _ (Or.inl rfl),h.tight (!s) i _ (Or.inl rfl),
    h.tight s i _ (Or.inr (Or.inl rfl)),h.tight (!s) i _ (Or.inr (Or.inl rfl)),
    h.tight s i _ (Or.inr (Or.inr rfl)),h.tight (!s) i _ (Or.inr (Or.inr rfl))]
  exact ⟨sub_neg.mpr h1,sub_self _,sub_self _,sub_pos.mpr h2⟩

theorem along (h : Incidence d) (s : Bool) (i : Fin n) :
    let e := d.2.2 s (succ i) - d.2.2 s i
    dot3 (d.1 (side i)) e < 0 ∧ dot3 (d.1 (side (succ i))) e = 0 ∧
    dot3 (d.1 (cap s)) e = 0 ∧ 0 < dot3 (d.1 (side (succ (succ i)))) e := by
  have h1 := h.slack s (succ i) (side i) (by
    simp only [incident,side,cap,Sum.inr.injEq,reduceCtorEq,false_or]
    exact not_or.mpr ⟨(sne h.hn i).symm,(Basic.next_next_ne h.hn i).symm⟩)
  have h2 := h.slack s i (side (succ (succ i))) (by
    simp only [incident,side,cap,Sum.inr.injEq,reduceCtorEq,false_or]
    exact not_or.mpr ⟨Basic.next_next_ne h.hn i,sne h.hn _⟩)
  dsimp only
  rw [dot_sub,dot_sub,dot_sub,dot_sub,
    h.tight s i _ (Or.inl rfl),h.tight s (succ i) _ (Or.inl rfl),
    h.tight s i _ (Or.inr (Or.inl rfl)),h.tight s (succ i) _ (Or.inr (Or.inl rfl)),
    h.tight s i _ (Or.inr (Or.inr rfl)),h.tight s (succ i) _ (Or.inr (Or.inr rfl))]
  exact ⟨sub_neg.mpr h1,sub_self _,sub_self _,sub_pos.mpr h2⟩

theorem nonzero (h : Incidence d) (s : Bool) (i : Fin n) : triple d s i ≠ 0 := by
  obtain ⟨ha,hb,hc,_⟩ := h.across s i
  obtain ⟨hf,hg,_⟩ := h.along s i
  exact normal_test _ _ _ _ _ (h.unit _) ha hb hc hf hg

theorem opposite (h : Incidence d) (s : Bool) (i : Fin n) :
    0 < triple d s i ↔ triple d (!s) i < 0 := by
  obtain ⟨ha,hb,hc,hr⟩ := h.across s i
  exact exchanged _ _ _ _ _ ha hb hc hr

theorem same_sign (h : Incidence d) (s : Bool) (i : Fin n) :
    0 < triple d s i ↔ 0 < triple d s (succ i) := by
  obtain ⟨ha,hb,hc,hr⟩ := h.along s i
  have ht := exchanged _ _ _ _ _ ha hb hc hr
  unfold triple
  rw [d_rot _ _ _,ht,d_swap,d_rot (d.1 (cap s)) (d.1 (side (succ i))),
    d_rot (d.1 (side (succ i))),neg_lt_zero]

theorem recover (h : Incidence d) : data (planes d) = d := by
  have hv : vertex (planes d) = d.2.2 := by
    funext s i
    have he := meet_of_dot _ _ _ (d.2.2 s i) (h.nonzero s i)
    rw [h.tight s i _ (Or.inl rfl),h.tight s i _ (Or.inr (Or.inl rfl)),
      h.tight s i _ (Or.inr (Or.inr rfl))] at he
    exact he
  rw [data,hv]
  rfl

theorem positive (h : Incidence d) (i : Fin n) (hi : 0 < triple d true i) :
    OpenPrism (planes d) := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) h.hn
  have cp := cycle_constant (fun j => 0 < triple d true j)
    (fun j => propext (h.same_sign true j).symm) hn
  have allp (j : Fin n) : 0 < triple d true j :=
    Eq.mp ((cp i).trans (cp j).symm) hi
  have he : vertex (planes d) = d.2.2 := congrArg (fun x : Trace n => x.2.2) h.recover
  refine ⟨h.hn,h.unit,?_,?_⟩
  · intro s j
    cases s
    · change 0 < (-1 : ℝ) * triple d false j
      rw [neg_one_mul,neg_pos]
      exact (h.opposite true j).mp (allp j)
    · change 0 < 1 * triple d true j
      rw [one_mul]
      exact allp j
  · rw [he]
    exact h.slack

end Incidence
end
end SteinitzPrism.Mesh.Closure
