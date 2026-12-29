module

public import PrismProofs.SteinitzPrism.CapArea

@[expose] public section

/-! Converting the cap's signed triangle moment to the finite fan bounds. -/
namespace SteinitzPrism.Mesh.Cap
open Finset Basic
noncomputable section
variable {n : ℕ} {P : Planes n}

theorem dot_sum {ι : Type} (v : Vec3) (I : Finset ι) (x : ι → Vec3) :
    dot3 v (∑ i ∈ I, x i) = ∑ i ∈ I, dot3 v (x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty,dot_zero]
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi,dot_add,ih]

theorem triple_proj (a v x : Vec3) : volEdge a v x = dot3 (cross3 a v) x / 2 := by
  unfold volEdge det3 dot3 cross3
  ring

theorem orthogonal (h : OpenPrism P) (ht : Tangent P) (s : Bool) (i : Fin n) :
    dot3 (axis P s) (corners P s i) = 0 := by
  rw [axis,corners,dot_symm,dot_scale,dot_symm,dot_sub,(on_three h s i).1,h.unit,ht]
  ring

theorem unit_axis (h : OpenPrism P) (s : Bool) : dot3 (axis P s) (axis P s) = 1 := by
  rw [axis,dot_scale,dot_symm,dot_scale,h.unit,mul_one,← pow_two,spin_sq]

theorem linear_form (N y v : Vec3) (hn : dot3 N N = 1) (hy : dot3 N y = 0) :
    volEdge N ((2:ℝ) • cross3 v N) y = dot3 v y := by
  have he : volEdge N ((2:ℝ) • cross3 v N) y =
      dot3 N N * dot3 v y - dot3 N y * dot3 v N := by
    simp only [volEdge,det3,dot3,cross3,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he,hn,hy]
  ring

theorem cap_moment (ht : Tangent P) (s : Bool) (v : Vec3) :
    3 * dot3 v (moment P (cap s)) =
    ∑ i, Fan.edge (axis P s) (corners P s) i *
       (3 * dot3 v (P.normal (cap s)) + (dot3 v (corners P s i) + dot3 v (corners P s (succ i)))) := by
  change 3 * dot3 v (spin s • ∑ i, triMom (P.normal (cap s))
    (P.level (cap s) • P.normal (cap s)) (vertex P s i) (vertex P s (succ i))) = _
  rw [ht, one_smul, dot_scale, dot_sum, mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fan.edge,axis,corners,spin_edge,triMom,dot_scale,dot_add,dot_sub]
  ring

theorem centered_dot (ht : Tangent P) (hc : Centered P) (s : Bool) (r : Fin n) (v : Vec3) :
    ∑ i, Fan.edge (axis P s) (corners P s) i *
       (dot3 v (corners P s i) + dot3 v (corners P s (succ i))) = 0 := by
  have he := cap_moment ht s v
  rw [hc,dot_scale] at he
  simp only [mul_add,sum_add_distrib] at he
  have he1 := area_eq P s r
  rw [← sum_mul,he1,← sum_add_distrib] at he
  simp only [← mul_add] at he
  linarith only [he]

theorem balanced (ht : Tangent P) (hc : Centered P) (s : Bool) (r : Fin n) :
    Fan.balanced (axis P s) (corners P s) := by
  intro v
  have he := centered_dot ht hc s r (cross3 (axis P s) v)
  simp only [triple_proj,← add_div,mul_div_assoc',← sum_div]
  rw [he,zero_div]

theorem cap_triangle (h : OpenPrism P) (ht : Tangent P) (hc : Centered P) (s : Bool) (i : Fin n) :
    Fan.edge (axis P s) (corners P s) i ≤ area P (cap s) / 3 := by
  have he := area_eq P s i
  rw [← he]
  exact Fan.triangle_bound _ _ i (balanced ht hc s i) (he.symm ▸ area_positive h s) (slice_ge h s)

theorem cap_value (h : OpenPrism P) (ht : Tangent P) (hc : Centered P) (s : Bool)
    (r : Fin n) (v : Vec3) (c : ℝ) (hp : ∀ i, 0 ≤ c + dot3 v (corners P s i)) :
    c + dot3 v (corners P s r) ≤ 3 * c := by
  have he (i : Fin n) := linear_form _ _ v (unit_axis h s) (orthogonal h ht s i)
  rw [← he]
  apply Fan.vertex_bound _ _ _ (balanced ht hc s r) _ (slice_ge h s r)
  · exact fun i => by rw [he]; exact hp i
  · rw [area_eq P s r]
    exact area_positive h s
end
end SteinitzPrism.Mesh.Cap
