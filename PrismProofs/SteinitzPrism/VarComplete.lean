module

public import PrismProofs.SteinitzPrism.VarRims
public import PrismProofs.SteinitzPrism.VarSecond

@[expose] public section

/-! The two triangles of each side have a cancelling diagonal. Summing
over the prism pairs the vertical edges by the cyclic permutation. -/
namespace SteinitzPrism.Mesh.Motion
noncomputable section
open Finset
variable {n : ℕ} {P : Planes n} {v : Face n → Vec3} {xd : Bool → Fin n → Vec3}

theorem dot_sum (v x y : Vec3) : dot3 v (x + y) = dot3 v x + dot3 v y := by vnorm

theorem triangleD (N v a b c X Y Z : Vec3) (hN : dot3 N N = 1) (hv : dot3 v N = 0)
    (ha : dot3 N a = 1) (hb : dot3 N b = 1) (hc : dot3 N c = 1) :
    dot3 v (triMomD N a b c v X Y Z) =
      flow N v a b X Y + flow N v b c Y Z + flow N v c a Z X := by
  rw [triMomD,dot_sum,dot_smul_right,dot_smul_right]
  exact triangle N v a b c X Y Z hN hv ha hb hc

theorem sideD (hP : OpenPrism P) (hT : Tangent P) (hv : ∀ j, dot3 (v j) (P.normal j) = 0)
    (xd : Bool → Fin n → Vec3) (i : Fin n) :
    dot3 (v (side i)) (momD P v xd (side i)) =
      right P v xd i + left P v xd i + (top P v xd i + bottom P v xd i) := by
  have a := (vertex_dots P hT hP false (prev i)).2.2
  have b := (vertex_dots P hT hP false i).2.1
  have c := (vertex_dots P hT hP true i).2.1
  have d := (vertex_dots P hT hP true (prev i)).2.2
  rw [succ_prev] at a d
  change dot3 _ (sideMomD _ _ _ _) = _
  rw [sideMomD,dot_sum,triangleD _ _ _ _ _ _ _ _ (hP.unit _) (hv _) a b c,
    triangleD _ _ _ _ _ _ _ _ (hP.unit _) (hv _) a c d,
    reverse _ _ (vertex P false (prev i)) (vertex P true i)]
  unfold top bottom right left
  ring

theorem summed (hP : OpenPrism P) (hT : Tangent P) (hv : ∀ j, dot3 (v j) (P.normal j) = 0)
    (hcap : ∀ s, v (cap s) = 0) (he : VertexEqs P v xd) :
    (∑ j, dot3 (v j) (momD P v xd j)) =
    -(∑ i, (edgeTerm P v (side i) (side (succ i)) (vertex P false i) (vertex P true i)
      + ∑ s : Bool, edgeTerm P v (cap s) (side i) (vertex P s (prev i)) (vertex P s i))) := by
  have hz (s : Bool) : dot3 (v (.inl s)) (momD P v xd (.inl s)) = 0 := by
    rw [show v (.inl s) = 0 from hcap s]
    vnorm
  rw [Fintype.sum_sum_type]
  simp only [hz,sum_const_zero,zero_add]
  change (∑ i, dot3 (v (side i)) (momD P v xd (side i))) = _
  simp only [sideD hP hT hv,sum_add_distrib]
  rw [← sum_succ (left P v xd),← sum_add_distrib,← sum_add_distrib]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [vertical hP hT he,horizontal hP hT he hcap]
  ring

theorem algebra (P : Planes n) (hP : OpenPrism P) (hT : Tangent P) : VariationAlgebra P := by
  intro v hv hcap xd he
  rw [summed hP hT hv hcap he,sub_neg_eq_add,variation]
  congr 1
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem minimum_variation (P : Planes n) (hP : Minimum P) (ht : Tangent P) :
    Centered P ∧ Stable P :=
  minimum_tangent_centered_stable_of_algebra algebra P hP ht

end
end SteinitzPrism.Mesh.Motion
