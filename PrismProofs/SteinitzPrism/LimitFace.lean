module

public import PrismProofs.SteinitzPrism.LimitCone

@[expose] public section

namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Finset SphereProof
variable {n : ℕ} {d : Trace n}

theorem Weak.local_max (w : Weak d) (hd : Regular d) (he : Edges d)
    (u x : Vec3) (hx : Inside (planes d) x) (s : Bool) (i : Fin n)
    (ha : dot3 u (d.2.2 (!s) i) ≤ dot3 u (d.2.2 s i) ∨ dot3 (d.1 (cap s)) x = d.2.1 (cap s))
    (hb : dot3 u (d.2.2 s (succ i)) ≤ dot3 u (d.2.2 s i) ∨
      dot3 (d.1 (side i)) x = d.2.1 (side i))
    (hc : dot3 u (d.2.2 s (prev i)) ≤ dot3 u (d.2.2 s i) ∨
      dot3 (d.1 (side (succ i))) x = d.2.1 (side (succ i))) :
    dot3 u x ≤ dot3 u (d.2.2 s i) := by
  have v := w.three s i
  have a := w.three (!s) i
  have b := w.three s (succ i)
  have c := w.three s (prev i)
  rw [Basic.next_prev] at c
  rw [← sub_nonpos,← dot_sub]
  refine cone_bound _ _ _ u (d.2.2 (!s) i-d.2.2 s i) (d.2.2 s (succ i)-d.2.2 s i)
    (d.2.2 s (prev i)-d.2.2 s i) _ (hd s i) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [dot_sub,dot_sub,dot_sub,v.1,v.2.1,v.2.2,a.2.1,a.2.2,sub_self,sub_self]
    exact ⟨sub_neg.mpr (he.across s i),rfl,rfl⟩
  · rw [dot_sub,dot_sub,dot_sub,v.1,v.2.1,v.2.2,b.1,b.2.1,sub_self,sub_self]
    exact ⟨sub_neg.mpr (he.forward s i),rfl,rfl⟩
  · rw [dot_sub,dot_sub,dot_sub,v.1,v.2.1,v.2.2,c.1,c.2.2,sub_self,sub_self]
    exact ⟨sub_neg.mpr (he.backward s i),rfl,rfl⟩
  · rwa [dot_sub,dot_sub,v.1,sub_nonpos,sub_eq_zero]
  · rwa [dot_sub,dot_sub,v.2.1,sub_nonpos,sub_eq_zero]
  · rwa [dot_sub,dot_sub,v.2.2,sub_nonpos,sub_eq_zero]
  · rw [dot_sub,v.1]
    exact sub_nonpos.mpr (hx _)
  · rw [dot_sub,v.2.1]
    exact sub_nonpos.mpr (hx _)
  · rw [dot_sub,v.2.2]
    exact sub_nonpos.mpr (hx _)

theorem Weak.face_max (w : Weak d) (hd : Regular d) (he : Edges d)
    (u x : Vec3) (j : Face n) (hx : On (planes d) j x) :
    ∃ s i, incident s i j ∧ dot3 u x ≤ dot3 u (d.2.2 s i) := by
  classical
  let set := univ.filter (fun k : Bool × Fin n => incident k.1 k.2 j)
  have hne : set.Nonempty := by
    let b := loc j (start w.hn j)
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,at_face j _⟩⟩
  obtain ⟨⟨s,i⟩,hm,hmax⟩ := exists_max_image set (fun k => dot3 u (corner d k)) hne
  have hj : incident s i j := (mem_filter.mp hm).2
  have le (t : Bool) (k : Fin n) (hl : incident t k j) :
      dot3 u (d.2.2 t k) ≤ dot3 u (d.2.2 s i) := hmax (t,k) (mem_filter.mpr ⟨mem_univ _,hl⟩)
  refine ⟨s,i,hj,w.local_max hd he u x hx.1 s i ?_ ?_ ?_⟩
  · rcases hj with h|h|h
    · rw [← h]
      exact Or.inr hx.2
    · exact Or.inl (le _ _ (Or.inr (Or.inl h)))
    · exact Or.inl (le _ _ (Or.inr (Or.inr h)))
  · rcases hj with h|h|h
    · exact Or.inl (le _ _ (Or.inl h))
    · rw [← h]
      exact Or.inr hx.2
    · exact Or.inl (le _ _ (Or.inr (Or.inl h)))
  · rcases hj with h|h|h
    · exact Or.inl (le _ _ (Or.inl h))
    · exact Or.inl (le _ _ (Or.inr (Or.inr (by rw [Basic.next_prev,h]))))
    · rw [← h]
      exact Or.inr hx.2

theorem max_at_corner {P : Planes n} (h : OpenPrism P) (u x : Vec3) (hx : Inside P x) :
    ∃ k, dot3 u x ≤ dot3 u (corner (data P) k) := by
  have hn : (univ : Finset (Bool × Fin n)).Nonempty :=
    ⟨(true,⟨0,by have := h.hn; omega⟩),mem_univ _⟩
  obtain ⟨⟨s,i⟩,_,hmax⟩ := exists_max_image univ (fun k => dot3 u (corner (data P) k)) hn
  exact ⟨(s,i),(weak_of_open h).local_max (regular_of_open h) (edges_of_open h) u x hx s i
    (Or.inl (hmax (!s,i) (mem_univ _))) (Or.inl (hmax (s,succ i) (mem_univ _)))
    (Or.inl (hmax (s,prev i) (mem_univ _)))⟩

end
end SteinitzPrism.Mesh.Closure
