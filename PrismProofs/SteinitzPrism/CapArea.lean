module

public import PrismProofs.SteinitzPrism.MeshBasic
public import PrismProofs.SteinitzPrism.FanCentroid

@[expose] public section

/-! The supporting planes certify the orientation of every cap fan, even for
a pair of nonparallel caps. No planar realization is assumed. -/
namespace SteinitzPrism.Mesh.Cap
open Finset Basic
noncomputable section
variable {n : ℕ} {P : Planes n}

def axis (P : Planes n) (s : Bool) : Vec3 := spin s • P.normal (cap s)
def corners (P : Planes n) (s : Bool) (i : Fin n) : Vec3 := vertex P s i - P.normal (cap s)

theorem spin_sq (s : Bool) : spin s ^ 2 = 1 := by cases s <;> norm_num [spin]

theorem spin_det (a b c : Vec3) (z : ℝ) :
    det3 (z • a) b c = z * det3 a b c := by
  rw [det3, dot_symm,dot_scale,dot_symm,det3]

theorem spin_edge (a b c : Vec3) (z : ℝ) :
    volEdge (z • a) b c = z * volEdge a b c := by
  rw [volEdge,spin_det,volEdge]
  ring

theorem area_eq (P : Planes n) (s : Bool) (r : Fin n) :
    (∑ i, Fan.edge (axis P s) (corners P s) i) = area P (cap s) := by
  let c := P.normal (cap s)
  have hp := Fan.permute r (fun i => volEdge (axis P s) c (vertex P s i))
  dsimp only [c] at hp
  simp only [Fan.edge,corners,Fan.move_origin,sum_sub_distrib,sum_add_distrib]
  rw [hp,add_sub_cancel_right]
  change (∑ i, volEdge (spin s • P.normal (cap s)) (vertex P s i) (vertex P s (succ i))) =
    spin s * ∑ i, volEdge (P.normal (cap s)) (vertex P s i) (vertex P s (succ i))
  simp only [spin_edge,mul_sum]

theorem identity (N a b u v : Vec3)
    (hn : dot3 N N = 1) (hu : dot3 N u = 0) (hv : dot3 N v = 0) :
    det3 N a b * det3 N u v = dot3 a u * dot3 b v - dot3 a v * dot3 b u := by
  have h : det3 N a b * det3 N u v =
      dot3 N N * (dot3 a u * dot3 b v - dot3 a v * dot3 b u)
      - dot3 N u * (dot3 a N * dot3 b v - dot3 a v * dot3 b N)
      + dot3 N v * (dot3 a N * dot3 b u - dot3 a u * dot3 b N) := by
    unfold det3 dot3 cross3
    ring
  rw [h,hn,hu,hv]
  ring

theorem corner_diff (P : Planes n) (s : Bool) (i r : Fin n) :
    corners P s i - corners P s r = vertex P s i - vertex P s r := by
  rw [corners,corners,sub_sub_sub_cancel_right]

theorem slice_eq (h : OpenPrism P) (s : Bool) (r i : Fin n) :
    (spin s * det3 (P.normal (cap s)) (P.normal (side i)) (P.normal (side (succ i)))) *
      (2 * Fan.slice (axis P s) (corners P s) r i) =
    (P.level (side i) - dot3 (P.normal (side i)) (vertex P s (succ i))) *
      (P.level (side (succ i)) - dot3 (P.normal (side (succ i))) (vertex P s r)) := by
  have aux (j : Fin n) : dot3 (P.normal (cap s)) (vertex P s j - vertex P s r) = 0 := by
    rw [dot_sub,(on_three h s j).1,(on_three h s r).1,sub_self]
  have he := identity (P.normal (cap s)) (P.normal (side i)) (P.normal (side (succ i)))
    (vertex P s i - vertex P s r) (vertex P s (succ i) - vertex P s r)
    (h.unit _) (aux _) (aux _)
  rw [dot_sub,dot_sub,dot_sub,dot_sub,(on_three h s i).2.1,(on_three h s i).2.2,
    (on_three h s (succ i)).2.1] at he
  rw [Fan.slice,corner_diff,corner_diff,axis,volEdge,spin_det]
  rw [show ∀ x y : ℝ, spin s * x * (2 * (spin s * y / 2)) = x * y from
    fun x y => by linarith only [congrArg (fun t : ℝ => t * x * y) (spin_sq s)]]
  rw [he]
  ring

theorem slice_ge (h : OpenPrism P) (s : Bool) (r i : Fin n) :
    0 ≤ Fan.slice (axis P s) (corners P s) r i := by
  have ht := slice_eq h s r i
  have h1 := mul_nonneg (sub_nonneg.mpr (forward h s i).le)
    (sub_nonneg.mpr (admissible h s r (side (succ i))))
  rw [← ht] at h1
  have hx := nonneg_of_mul_nonneg_right h1 (h.orient s i)
  linarith only [hx]

theorem area_positive (h : OpenPrism P) (s : Bool) : 0 < area P (cap s) := by
  let r : Fin n := ⟨0,by have := h.hn; omega⟩
  rw [← area_eq P s r,← Fan.sum_slice _ _ r]
  refine sum_pos' (fun i _ => slice_ge h s r i) ⟨succ r,mem_univ _,?_⟩
  have hv : dot3 (P.normal (side (succ (succ r)))) (vertex P s r) <
      P.level (side (succ (succ r))) := by
    apply h.strict
    simp only [incident,side,cap,Sum.inr.injEq,reduceCtorEq,false_or]
    exact not_or.mpr ⟨next_next_ne h.hn r, next_ne (by have := h.hn; omega) (succ r)⟩
  have hp := mul_pos (sub_pos.mpr (forward h s (succ r))) (sub_pos.mpr hv)
  rw [← slice_eq h s r (succ r)] at hp
  have hx := pos_of_mul_pos_right hp (h.orient s (succ r)).le
  linarith only [hx]

end
end SteinitzPrism.Mesh.Cap
