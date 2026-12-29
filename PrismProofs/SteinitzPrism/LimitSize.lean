module

public import PrismProofs.SteinitzPrism.LimitVolume
public import PrismProofs.SteinitzPrism.LimitWedge

@[expose] public section

/-! A bound for the diameter at fixed volume with a constant depending
only on the combinatorial size. The constant need not be optimal. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Finset SphereProof
variable {n : ℕ} {P : Planes n}

def bound (n : ℕ) (A : ℝ) :=
  ∑ j : Face n, ∑ _ : Fin (deg j), 3*(multiplier n*A)^2

theorem bound_nonneg (n : ℕ) (A : ℝ) : 0 ≤ bound n A :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))

theorem extreme_bound (h : OpenPrism P) (hV : volume P = 1) {A : ℝ} (hA : surface P ≤ A)
    (z e : Vec3) (hz : Inside P z) (he : dot3 e e = 1)
    (s : Bool) (i : Fin n) : |dot3 e (vertex P s i-z)| ≤ bound n A := by
  let g := fun a : Bool × Fin n => |dot3 e (vertex P a.1 a.2-z)|
  obtain ⟨k,_,hk⟩ := exists_max_image univ g ⟨(s,i),mem_univ _⟩
  let d := vertex P k.1 k.2-z
  have hl : ∀ (a : Bool) (j : Fin n), |dot3 e (vertex P a j-z)| ≤ |dot3 e d| :=
    fun a j => hk (a,j) (mem_univ _)
  have hs (j : Face n) (m : Fin (deg j)) : Inside P (rimPoints (vertex P) j m) :=
    vertex_inside h _ _
  have hf (j : Face n) (m : Fin (deg j)) :
      |dot3 e (rimPoints (vertex P) j m-z)| ≤ |dot3 e d| := hl _ _
  have hu (j : Face n) (m : Fin (deg j)) :
      Small (cross3 d (rimPoints (vertex P) j m-z)) (multiplier n*surface P) :=
    cross_small h (vertex_inside h k.1 k.2) (hs j m) hz
  have hv : 18*(multiplier n*surface P)^2 ≤ 18*(multiplier n*A)^2 := by
    have hm := multiplier_pos n
    have := h.surface_pos
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hA hm.le) 2) (by norm_num)
  have hm : |dot3 e d| * signedContent h.hn (vertex P) z ≤ 6*bound n A := by
    unfold signedContent bound
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro m _
    let r := start h.hn j
    let l := walk j m
    have hv' := box_volume he (hf j r) (hf j m) (hf j l) (hu j r) (hu j m) (hu j l)
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans
      (hv'.trans (hv.trans_eq (by ring)))
  rw [content_eq h,hV] at hm
  exact (hl s i).trans (by linarith only [hm])

theorem diameter_bound (h : OpenPrism P) (hV : volume P = 1) {A : ℝ} (hA : surface P ≤ A)
    {z : Vec3} (hz : Inside P z) (s : Bool) (i : Fin n) :
    Small (vertex P s i-z) (bound n A) := by
  have aux := fun e he => extreme_bound h hV hA z e hz he s i
  have h1 := aux (1,0,0) (by norm_num [dot3])
  have h2 := aux (0,1,0) (by norm_num [dot3])
  have h3 := aux (0,0,1) (by norm_num [dot3])
  simp [dot3] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

end
end SteinitzPrism.Mesh.Closure
