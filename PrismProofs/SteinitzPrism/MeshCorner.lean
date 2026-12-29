module

public import PrismProofs.SteinitzPrism.MeshBasic

@[expose] public section

/-! At a leftmost corner the three edge rays have nonnegative first
coordinate. Cramer's rule then bounds every point in all the halfspaces.
This avoids a separate hull theorem for the cap-width argument. -/
namespace SteinitzPrism.Mesh.Basic
open Finset
noncomputable section
variable {n : ℕ} {P : Planes n}

theorem first_coordinate (a b c : Vec3) (hd : det3 a b c ≠ 0) :
    ∃ l m t : ℝ, ∀ v : Vec3, v.1 = l * dot3 a v + m * dot3 b v + t * dot3 c v := by
  refine ⟨(cross3 b c).1 / det3 a b c,(cross3 c a).1 / det3 a b c,
    (cross3 a b).1 / det3 a b c,fun v => ?_⟩
  field_simp
  unfold det3 dot3 cross3
  ring

theorem directions (a b c d e f : Vec3) (hd : det3 a b c ≠ 0)
    (ha : dot3 a d < 0 ∧ dot3 b d = 0 ∧ dot3 c d = 0)
    (hb : dot3 b e < 0 ∧ dot3 a e = 0 ∧ dot3 c e = 0)
    (hc : dot3 c f < 0 ∧ dot3 a f = 0 ∧ dot3 b f = 0)
    (hd0 : 0 ≤ d.1) (he0 : 0 ≤ e.1) (hf0 : 0 ≤ f.1)
    (x : Vec3) (hax : dot3 a x ≤ 0) (hbx : dot3 b x ≤ 0) (hcx : dot3 c x ≤ 0) :
    0 ≤ x.1 := by
  obtain ⟨l,m,t,proj⟩ := first_coordinate a b c hd
  have hl : l ≤ 0 := by
    have h := proj d
    rw [ha.2.1,ha.2.2,mul_zero,mul_zero,add_zero,add_zero] at h
    by_contra! hp
    exact (not_lt_of_ge hd0) (h.trans_lt (mul_neg_of_pos_of_neg hp ha.1))
  have hm : m ≤ 0 := by
    have h := proj e
    rw [hb.2.1,hb.2.2,mul_zero,mul_zero,zero_add,add_zero] at h
    by_contra! hp
    exact (not_lt_of_ge he0) (h.trans_lt (mul_neg_of_pos_of_neg hp hb.1))
  have ht : t ≤ 0 := by
    have h := proj f
    rw [hc.2.1,hc.2.2,mul_zero,mul_zero,zero_add,zero_add] at h
    by_contra! hp
    exact (not_lt_of_ge hf0) (h.trans_lt (mul_neg_of_pos_of_neg hp hc.1))
  rw [proj]
  exact add_nonneg (add_nonneg (mul_nonneg_of_nonpos_of_nonpos hl hax)
    (mul_nonneg_of_nonpos_of_nonpos hm hbx)) (mul_nonneg_of_nonpos_of_nonpos ht hcx)

theorem vertex_min (h : OpenPrism P) (x : Vec3) (hx : ∀ j, dot3 (P.normal j) x ≤ P.level j) :
    ∃ s i, (vertex P s i).1 ≤ x.1 := by
  have hn : (univ : Finset (Bool × Fin n)).Nonempty :=
    ⟨(true,⟨0,by have := h.hn; omega⟩),mem_univ _⟩
  obtain ⟨⟨s,i⟩,_,hm⟩ := exists_min_image _
    (fun z : Bool × Fin n => (vertex P z.1 z.2).1) hn
  have hle (t : Bool) (j : Fin n) : 0 ≤ (vertex P t j - vertex P s i).1 :=
    sub_nonneg.mpr (hm (t,j) (mem_univ _))
  refine ⟨s,i,sub_nonneg.mp ?_⟩
  have a := on_three h s i
  have b := on_three h (!s) i
  have c := on_three h s (succ i)
  have d := on_three h s (prev i)
  rw [next_prev] at d
  change 0 ≤ (x - vertex P s i).1
  refine directions _ _ _ _ _ _ (independent h s i) ?_ ?_ ?_
      (hle (!s) i) (hle s (succ i)) (hle s (prev i)) (x - vertex P s i) ?_ ?_ ?_
  · rw [dot_sub,dot_sub,dot_sub,a.1,a.2.1,a.2.2,b.2.1,b.2.2,sub_self,sub_self]
    exact ⟨sub_neg.mpr (by simpa using opposite h (!s) i),rfl,rfl⟩
  · rw [dot_sub,dot_sub,dot_sub,a.1,a.2.1,a.2.2,c.1,c.2.1,sub_self,sub_self]
    exact ⟨sub_neg.mpr (forward h s i),rfl,rfl⟩
  · rw [dot_sub,dot_sub,dot_sub,a.1,a.2.1,a.2.2,d.1,d.2.2,sub_self,sub_self]
    exact ⟨sub_neg.mpr (backward h s i),rfl,rfl⟩
  · rw [dot_sub,a.1]
    exact sub_nonpos.mpr (hx _)
  · rw [dot_sub,a.2.1]
    exact sub_nonpos.mpr (hx _)
  · rw [dot_sub,a.2.2]
    exact sub_nonpos.mpr (hx _)

theorem left_witness (h : OpenPrism P) (ht : Tangent P) :
    ∃ s i, (vertex P s i).1 ≤ -1 := by
  apply vertex_min h (-1,0,0)
  intro j
  rw [ht]
  have h1 := h.unit j
  unfold dot3 at h1 ⊢
  nlinarith only [h1,sq_nonneg ((P.normal j).1+1),sq_nonneg (P.normal j).2.1,
    sq_nonneg (P.normal j).2.2]
end
end SteinitzPrism.Mesh.Basic
