module

public import PrismProofs.SteinitzPrism.FanBound

@[expose] public section

/-! The vertex array is translated to the centroid. Its orientation is encoded
by the normal. Projecting the first moment and both fans onto the same edge
gives a finite certificate for the centroid triangle bound. -/
namespace SteinitzPrism.Mesh.Fan
open Finset
noncomputable section
variable {n : ℕ}

def edge (N : Vec3) (x : Fin n → Vec3) (i : Fin n) : ℝ :=
  volEdge N (x i) (x (succ i))

def slice (N : Vec3) (x : Fin n → Vec3) (r i : Fin n) : ℝ :=
  volEdge N (x i - x r) (x (succ i) - x r)

def balanced (N : Vec3) (x : Fin n → Vec3) : Prop :=
  ∀ v, ∑ i, edge N x i * (volEdge N v (x i) + volEdge N v (x (succ i))) = 0

theorem move_origin (N a b o : Vec3) :
    volEdge N (a-o) (b-o) = volEdge N a b + volEdge N o a - volEdge N o b := by
  simp only [volEdge, det3, dot3, cross3, Prod.fst_sub, Prod.snd_sub]
  ring

theorem plucker (N a b c v : Vec3) :
    volEdge N a b * volEdge N v c - volEdge N c b * volEdge N v a +
    volEdge N c a * volEdge N v b = 0 := by
  unfold volEdge det3 dot3 cross3
  ring

theorem sum_slice (N : Vec3) (x : Fin n → Vec3) (r : Fin n) :
    ∑ i, slice N x r i = ∑ i, edge N x i := by
  have hp := permute r (fun i => volEdge N (x r) (x i))
  simp only [slice, edge, move_origin, sum_sub_distrib, sum_add_distrib]
  rw [hp,add_sub_cancel_right]

theorem balanced_slice (N : Vec3) (x : Fin n → Vec3) (r : Fin n) (hb : balanced N x)
    (v : Vec3) :
    ∑ i, slice N x r i *
      (volEdge N v (x r) + volEdge N v (x i) + volEdge N v (x (succ i))) = 0 := by
  let g := fun i => volEdge N (x r) (x i) * (volEdge N v (x r) + volEdge N v (x i))
  have h (i : Fin n) : slice N x r i *
      (volEdge N v (x r) + volEdge N v (x i) + volEdge N v (x (succ i))) =
      edge N x i * (volEdge N v (x i) + volEdge N v (x (succ i))) + g i - g (succ i) := by
    rw [slice,move_origin,edge]
    dsimp only [g]
    linarith only [plucker N (x i) (x (succ i)) (x r) v]
  simp only [h,sum_sub_distrib,sum_add_distrib,hb v,zero_add,permute r g,sub_self]

theorem vertex_bound (N : Vec3) (x : Fin n → Vec3) (r : Fin n)
    (hb : balanced N x) (hpos : 0 < ∑ i, edge N x i)
    (ha : ∀ i, 0 ≤ slice N x r i) (v : Vec3) (c : ℝ)
    (hc : ∀ i, 0 ≤ c + volEdge N v (x i)) :
    c + volEdge N v (x r) ≤ 3 * c := by
  have hu : (∑ i, slice N x r i) * (volEdge N v (x r) - 2 * c) ≤ 0 := by
    rw [sum_mul,← balanced_slice N x r hb v]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha i)
    linarith only [hc i,hc (succ i)]
  rw [sum_slice] at hu
  by_contra! h
  exact (not_lt_of_ge hu) (mul_pos hpos (by linarith only [h]))

theorem increment (N : Vec3) (x : Fin n → Vec3) (r i : Fin n) :
    slice N x (succ r) i = slice N x r i + slice N x i r - slice N x (succ i) r := by
  simp only [slice,volEdge,det3,dot3,cross3,Prod.fst_sub,Prod.snd_sub]
  ring

theorem slice_as_height (N : Vec3) (x : Fin n → Vec3) (r i : Fin n) :
    slice N x i r = edge N x r + volEdge N (x (succ r) - x r) (x i) := by
  simp only [slice,edge,volEdge,det3,dot3,cross3,Prod.fst_sub,Prod.snd_sub]
  ring

theorem triangle_bound (N : Vec3) (x : Fin n → Vec3) (r : Fin n)
    (hb : balanced N x) (hpos : 0 < ∑ i, edge N x i)
    (ha : ∀ j i, 0 ≤ slice N x j i) :
    edge N x r ≤ (∑ i, edge N x i) / 3 := by
  let v := x (succ r) - x r
  have hz : slice N x r r = 0 := by
    simp [slice,volEdge,det3,dot3,cross3]
  have hsum := cyclic_bound r (slice N x r) (fun i => slice N x i r) hz (ha r)
    (fun i => by linarith only [increment N x r i,ha (succ r) i])
  have hv : volEdge N v (x r) = -edge N x r := by
    have he := slice_as_height N x r r
    change slice N x r r = edge N x r + volEdge N v (x r) at he
    linarith only [he,hz]
  have heq (i : Fin n) :
      slice N x r i * (slice N x i r + slice N x (succ i) r) =
      slice N x r i * (3 * edge N x r) +
      slice N x r i * (volEdge N v (x r) + volEdge N v (x i) + volEdge N v (x (succ i))) := by
    rw [slice_as_height N x r i,slice_as_height N x r (succ i),hv]
    dsimp only [v]
    ring
  simp only [heq,sum_add_distrib,← sum_mul,balanced_slice N x r hb v,add_zero,sum_slice] at hsum
  have h := le_of_mul_le_mul_left (show (∑ i, edge N x i) * (3 * edge N x r) ≤
      (∑ i, edge N x i) * (∑ i, edge N x i) by rw [← pow_two]; exact hsum) hpos
  linarith only [h]

end
end SteinitzPrism.Mesh.Fan
