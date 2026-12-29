module

public import PrismProofs.SteinitzPrism.FanCoordinates

@[expose] public section

/-! Pick a triangle by minimizing an edge-area ratio. Edges at the fan
vertex have zero denominator and need no division. -/
namespace SteinitzPrism.Mesh.Closure.Tiling
noncomputable section
open SphereProof Finset
variable {n : ℕ} {P : Planes n} {j : Face n} {x : Vec3}

theorem on_rim (hp : OpenPrism P) (j : Face n) (i : Fin (deg j)) :
    On P j (point P j i) := ⟨vertex_inside hp _ _,X_face hp _ _ _⟩

theorem side_coord (P : Planes n) (j : Face n) (x : Vec3) (k : Fin (deg j)) :
    fan P j x k = det3 (P.normal j) (segment P j k) (x-point P j k) := by
  rw [fan,d_swap,d_rsub,d_rsub,neg_sub]

theorem fan_self (P : Planes n) (j : Face n) (k : Fin (deg j)) :
    fan P j (point P j k) k = 0 := by
  rw [side_coord,sub_self,d_zero]

theorem fan_next (P : Planes n) (j : Face n) (k : Fin (deg j)) :
    fan P j (point P j (walk j k)) k = 0 := by
  rw [side_coord]
  exact d_same _ _

theorem fan_strict (hp : OpenPrism P) {i k : Fin (deg j)} (h₁ : i ≠ k)
    (h₂ : i ≠ walk j k) : 0 < fan P j (point P j i) k := by
  rw [side_coord]
  exact (left_face hp j).left k i h₁ h₂

theorem skip_ne (hn : 3 ≤ n) (j : Face n) (k : Fin (deg j)) :
    walk j (walk j k) ≠ k := fun he =>
  (walk_disj hn j k).2 ((walk j).injective (he.trans ((walk j).apply_symm_apply k).symm))

theorem fan_cone (P : Planes n) (j : Face n) (i : Fin (deg j)) (z a b c u : Vec3) :
    fan P j (cone z a b c u) i = (1-total u)*fan P j z i + u.1*fan P j a i +
      u.2.1*fan P j b i + u.2.2*fan P j c i := by
  simp only [fan,cone_blend,blend,total,d_sub,d_add,d_smul]
  ring

theorem fan_blend (P : Planes n) (j : Face n) (i : Fin (deg j))
    (a b c u : Vec3) (hu : total u = 1) :
    fan P j (blend a b c u) i =
      u.1*fan P j a i + u.2.1*fan P j b i + u.2.2*fan P j c i := by
  rw [← cone_face hu 0,fan_cone,hu,sub_self,zero_mul,zero_add]

theorem choose_edge (hp : OpenPrism P) (hx : On P j x) (r : Fin (deg j)) :
    ∃ i, 0 < fan P j (point P j r) i ∧
      ∀ k, fan P j x i / fan P j (point P j r) i * fan P j (point P j r) k ≤ fan P j x k := by
  classical
  let b := point P j r
  let S := univ.filter (fun i => 0 < fan P j b i)
  have hs : S.Nonempty := by
    by_contra h
    have he (i) : fan P j b i ≤ 0 := le_of_not_gt
      (fun hi => h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    have ht := sum_nonpos (s:=univ) (fun i _ => he i)
    rw [fan_sum] at ht
    exact (mul_pos (by norm_num) (area_pos hp j)).not_ge ht
  obtain ⟨i,hi,hm⟩ := exists_min_image S (fun i => fan P j x i / fan P j b i) hs
  refine ⟨i,(mem_filter.mp hi).2,fun k => ?_⟩
  by_cases hk : 0 < fan P j b k
  · exact (le_div_iff₀ hk).mp (hm k (mem_filter.mpr ⟨mem_univ _,hk⟩))
  have he : fan P j (point P j r) k = 0 :=
    le_antisymm (not_lt.mp hk) (fan_pos hp (on_rim hp j r) k)
  rw [he,mul_zero]
  exact fan_pos hp hx k

theorem face_cover (hp : OpenPrism P) (hx : On P j x) (r : Fin (deg j)) :
    ∃ (i : Fin (deg j)) (u : Vec3), 0 < fan P j (point P j r) i ∧
      nonneg u ∧ total u = 1 ∧
      x = blend (point P j r) (point P j i) (point P j (walk j i)) u := by
  obtain ⟨i,hi,hm⟩ := choose_edge hp hx r
  obtain ⟨u,hu,he⟩ := in_plane (hp.unit j) (X_face hp j P.level r) (X_face hp j P.level i)
    (X_face hp j P.level (walk j i)) hi hx.2
  refine ⟨i,u,hi,?_,hu,he⟩
  have ha : u.1 = fan P j x i / fan P j (point P j r) i := by
    apply (eq_div_iff hi.ne').mpr
    change x = blend (point P j r) (point P j i) (point P j (walk j i)) u at he
    rw [he,fan_blend _ _ _ _ _ _ _ hu,fan_self,fan_next,mul_zero,mul_zero,add_zero,add_zero]
  have hb (k) : 0 ≤ u.2.1*fan P j (point P j i) k +
      u.2.2*fan P j (point P j (walk j i)) k := by
    have hk := hm k
    rw [← ha,he,fan_blend _ _ _ _ _ _ _ hu] at hk
    linarith only [hk]
  refine ⟨ha.symm ▸ div_nonneg (fan_pos hp hx i) hi.le,?_,?_⟩
  · have h := hb (walk j i)
    rw [fan_self,mul_zero,add_zero] at h
    exact nonneg_of_mul_nonneg_left h
      (fan_strict hp (walk_disj hp.hn j i).1.symm (skip_ne hp.hn j i).symm)
  · have h := hb ((walk j).symm i)
    have he₀ : fan P j (point P j i) ((walk j).symm i) = 0 := by
      simpa only [Equiv.apply_symm_apply] using fan_next P j ((walk j).symm i)
    rw [he₀,mul_zero,zero_add] at h
    exact nonneg_of_mul_nonneg_left h
      (fan_strict hp (walk_disj hp.hn j i).2 (by rw [Equiv.apply_symm_apply]; exact (walk_disj hp.hn j i).1))

end
end SteinitzPrism.Mesh.Closure.Tiling
