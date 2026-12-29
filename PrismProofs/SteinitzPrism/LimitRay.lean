module

public import PrismProofs.SteinitzPrism.LimitFlat

@[expose] public section

namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Finset SphereProof
variable {n : ℕ} {P : Planes n} {v x y : Vec3}

theorem normal_in_direction (h : OpenPrism P) (hv : v ≠ 0) :
    ∃ j, 0 < dot3 (P.normal j) v := by
  by_contra! hneg
  have hz : ∀ j, dot3 (P.normal j) v = 0 := by
    have hsum := T_shift h v P.level P.level
    unfold T shift at hsum
    have hb : ∀ j ∈ univ, dot3 (P.normal j) v * B P j P.level P.level ≤ 0 :=
      fun j _ => mul_nonpos_of_nonpos_of_nonneg (hneg j) (B_pos h j).le
    intro j
    have hx := (sum_eq_zero_iff_of_nonpos hb).mp hsum j (mem_univ _)
    exact (mul_eq_zero.mp hx).resolve_right (B_pos h j).ne'
  let i : Fin n := ⟨0,by have := h.hn; omega⟩
  have he := meet_of_dot _ _ _ v (Basic.independent h true i)
  rw [hz,hz,hz] at he
  exact hv (by simpa [meet] using he.symm)

theorem cast_ray (h : OpenPrism P) (hv : v ≠ 0) (hx : Inside P x) :
    ∃ (j : Face n) (t : ℝ), 0 ≤ t ∧ On P j (x+t • v) := by
  classical
  let a (j : Face n) := dot3 (P.normal j) v
  let b (j : Face n) := P.level j - dot3 (P.normal j) x
  have hb (j : Face n) : 0 ≤ b j := sub_nonneg.mpr (hx j)
  let s := univ.filter fun j => 0 < a j
  have hs : s.Nonempty := by
    obtain ⟨j,hj⟩ := normal_in_direction h hv
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨j,hj,hm⟩ := exists_min_image s (fun j => b j/a j) hs
  have hp := (mem_filter.mp hj).2
  let t := b j/a j
  have ht : 0 ≤ t := div_nonneg (hb _) hp.le
  refine ⟨j,t,ht,?_,?_⟩
  · intro k
    have he : t*a k ≤ b k := by
      by_cases hk : 0 < a k
      · exact (le_div_iff₀ hk).mp (hm k (mem_filter.mpr ⟨mem_univ _,hk⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp hk)).trans (hb k)
    rw [dot_add,dot_smul]
    unfold a b at he
    linarith only [he]
  · have he : t*a j = b j := div_mul_cancel₀ _ hp.ne'
    rw [dot_add,dot_smul]
    unfold a b at he
    linarith only [he]

theorem Inside.mix {s t : ℝ} (hx : Inside P x) (hy : Inside P y)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : s+t = 1) : Inside P (s • x+t • y) := by
  intro j
  rw [dot_add,dot_smul,dot_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx j) hs)
    (mul_le_mul_of_nonneg_left (hy j) ht)).trans_eq (by rw [← add_mul,hh,one_mul])

theorem Inside.three {z : Vec3} {s t : ℝ} (hx : Inside P x) (hy : Inside P y) (hz : Inside P z)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : s+t ≤ 1) :
    Inside P (z+s • (x-z)+t • (y-z)) := by
  intro j
  simp only [dot_add,dot_smul,dot_sub]
  have hw : 0 ≤ 1-s-t := by linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_left (hx j) hs,mul_le_mul_of_nonneg_left (hy j) ht,
    mul_le_mul_of_nonneg_left (hz j) hw]

end
end SteinitzPrism.Mesh.Closure
