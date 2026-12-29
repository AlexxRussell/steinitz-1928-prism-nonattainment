module

public import PrismProofs.SteinitzPrism.MeshInfimum

@[expose] public section

/-! Quantitative estimates on a single face. For two points of a face,
the determinant against any of its sides is a difference of two fan
triangles. Summing along the polygon bounds every face chord. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Finset SphereProof
variable {n : ℕ} {P : Planes n}

def Inside (P : Planes n) (x : Vec3) := ∀ j, dot3 (P.normal j) x ≤ P.level j
def On (P : Planes n) (j : Face n) (x : Vec3) :=
  Inside P x ∧ dot3 (P.normal j) x = P.level j
abbrev point (P : Planes n) (j : Face n) := X P j P.level
abbrev segment (P : Planes n) (j : Face n) := edge (walk j) (point P j)
def fan (P : Planes n) (j : Face n) (z : Vec3) (i : Fin (deg j)) :=
  det3 (P.normal j) (point P j i - z) (segment P j i)

theorem vertex_inside (h : OpenPrism P) (s : Bool) (i : Fin n) :
    Inside P (vertex P s i) := Basic.admissible h s i

theorem area_pos (h : OpenPrism P) (j : Face n) : 0 < area P j := by
  have h1 := B_pos h j
  rw [B_area] at h1
  exact h1

theorem area_le (h : OpenPrism P) (j : Face n) : area P j ≤ surface P :=
  single_le_sum (f := area P) (fun k _ => (area_pos h k).le) (mem_univ j)

theorem fan_sum (P : Planes n) (j : Face n) (z : Vec3) :
    ∑ i, fan P j z i = 2*area P j := by
  have h : mix (P.normal j) (walk j) (point P j - fun _ => z) (point P j) = area P j := by
    rw [mix_sub,mix_const,sub_zero]
    exact B_area P P.level j
  rw [← h,mix,← sum_div]
  simp only [fan,Pi.sub_apply,segment]
  ring

theorem fan_pos (h : OpenPrism P) {j : Face n} {z : Vec3} (hz : On P j z) (i : Fin (deg j)) :
    0 ≤ fan P j z i := by
  have hg : dot3 (P.normal j) (point P j i - z) = 0 := by
    rw [dot_sub, X_face h, hz.2,sub_self]
  obtain ⟨t,ht,hp⟩ := X_edge_cross h j P.level i
  have h₀ : 0 ≤ dot3 (P.normal (out j i)) (point P j i-z) := by
    rw [dot_sub,(X_out h j P.level i).1]
    exact sub_nonneg.mpr (hz.1 _)
  rw [fan,d_swap,segment,point,ht,d_smul,d_cross _ _ _ (h.unit j) hg,mul_neg,neg_neg]
  exact mul_nonneg (hp rfl).le h₀

theorem fan_le (h : OpenPrism P) {j : Face n} {z : Vec3} (hz : On P j z) (i : Fin (deg j)) :
    fan P j z i ≤ 2*area P j := by
  rw [← fan_sum P j z]
  exact single_le_sum (f := fan P j z) (fun k _ => fan_pos h hz k) (mem_univ i)

theorem chord_step (h : OpenPrism P) {j : Face n} {x y : Vec3} (hx : On P j x) (hy : On P j y)
    (i : Fin (deg j)) : |det3 (P.normal j) (segment P j i) (x-y)| ≤ 2*area P j := by
  have he : det3 (P.normal j) (segment P j i) (x-y) = fan P j x i - fan P j y i := by
    rw [d_swap,d_sub,fan,fan,d_sub,d_sub]
    ring
  rw [he,abs_le]
  constructor <;> linarith only [fan_pos h hx i,fan_pos h hy i,fan_le h hx i,fan_le h hy i]

theorem cyclic_chain {m : ℕ} (f : Fin m → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ i, |f (succ i)-f i| ≤ C) (r : Fin m) (hr : r.val = 0)
    (i : Fin m) : |f i-f r| ≤ (m:ℝ)*C := by
  have hu : ∀ (a : ℕ) (ha : a < m), |f ⟨a,ha⟩-f r| ≤ (a:ℝ)*C := by
    intro a ha
    induction a with
    | zero =>
      have he : (⟨0,ha⟩ : Fin m) = r := Fin.ext hr.symm
      simp [he]
    | succ k ih =>
      have hk : k < m := by omega
      have he : succ (⟨k,hk⟩ : Fin m) = ⟨k+1,ha⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt ha
      have hx := h ⟨k,hk⟩
      rw [he] at hx
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (abs_sub_le _ (f ⟨k,hk⟩) _).trans
        ((add_le_add hx (ih hk)).trans_eq (add_comm _ _))
  exact (hu i i.isLt).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hc)

theorem forward_or_reverse (j : Face n) (i : Fin (deg j)) :
    walk j i = succ i ∨ walk j (succ i) = i := by
  cases j with
  | inl s =>
    cases s
    · right; exact ps _
    · left; rfl
  | inr => left; rfl

theorem chord_bound (h : OpenPrism P) {j : Face n} {x y : Vec3} (hx : On P j x) (hy : On P j y)
    (r i : Fin (deg j)) (hr : r.val = 0) :
    |det3 (P.normal j) (point P j i-point P j r) (x-y)| ≤ (deg j:ℝ)*(2*area P j) := by
  rw [d_sub]
  refine cyclic_chain (fun k => det3 (P.normal j) (point P j k) (x-y))
    _ (by have := area_pos h j; positivity) ?_ r hr i
  intro k
  rcases forward_or_reverse j k with hk | hk
  · have he := chord_step h hx hy k
    rw [segment,edge,hk,d_sub] at he
    exact he
  · have he := chord_step h hx hy (succ k)
    rw [segment,edge,hk,d_sub,abs_sub_comm] at he
    exact he

end
end SteinitzPrism.Mesh.Closure
