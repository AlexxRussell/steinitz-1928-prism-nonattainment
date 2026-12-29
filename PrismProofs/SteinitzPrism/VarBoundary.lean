module

public import PrismProofs.SteinitzPrism.VarAlg

@[expose] public section

/-! A triangle moment changes by the sum of its three moving-edge
contributions. The component along an edge has zero determinant. -/
namespace SteinitzPrism.Mesh.Motion
noncomputable section

def flow (N v a b X Y : Vec3) : ℝ :=
  ((2 * dot3 v a + dot3 v b) * det3 N X (b-a) +
   (dot3 v a + 2 * dot3 v b) * det3 N Y (b-a)) / 6

theorem reverse (N v a b X Y : Vec3) :
    flow N v b a Y X = -flow N v a b X Y := by
  have he (z : Vec3) : det3 N z (a - b) = -det3 N z (b - a) := by vnorm
  rw [flow,flow,he,he]
  ring

theorem plucker (N v d e X : Vec3) (hv : dot3 v N = 0) :
    dot3 v X * det3 N d e =
      dot3 v d * det3 N X e + dot3 v e * det3 N d X := by
  linear_combination (norm := vnorm) det3 X d e * hv

theorem cycle (N a b c : Vec3) :
    det3 N (c-b) (a-b) = det3 N (b-a) (c-a) := by vnorm

theorem corner (N v a b c X : Vec3) (hv : dot3 v N = 0) :
    dot3 v X * det3 N (b-a) (c-a) =
      (dot3 v b - dot3 v a) * det3 N X (c-a) -
      (dot3 v c - dot3 v a) * det3 N X (b-a) := by
  rw [plucker N v _ _ X hv,show dot3 v (b-a) = dot3 v b - dot3 v a by vnorm,
    show dot3 v (c-a) = dot3 v c - dot3 v a by vnorm,
    show det3 N (b-a) X = - det3 N X (b-a) by vnorm]
  ring

theorem triangle (N v a b c X Y Z : Vec3) (hN : dot3 N N = 1) (hv : dot3 v N = 0)
    (ha : dot3 N a = 1) (hb : dot3 N b = 1) (hc : dot3 N c = 1) :
    ((det3 v (b-a) (c-a) + det3 N (Y-X) (c-a) + det3 N (b-a) (Z-X)) / 2 / 3) *
        dot3 v (a+b+c) + (det3 N (b-a) (c-a) / 2 / 3) * dot3 v (X+Y+Z) =
      flow N v a b X Y + flow N v b c Y Z + flow N v c a Z X := by
  have hp : det3 v (b-a) (c-a) = 0 := by
    linear_combination (norm := vnorm) plane_det N v b c hN hb hc hv -
      plane_det N v b a hN hb ha hv - plane_det N v a c hN ha hc hv
  have hd : det3 N (Y-X) (c-a) + det3 N (b-a) (Z-X) =
      det3 N X (b-a) + det3 N X (a-c) + det3 N Y (c-b) +
      det3 N Y (b-a) + det3 N Z (a-c) + det3 N Z (c-b) := by vnorm
  have hx := corner N v a b c X hv
  have hy := corner N v b c a Y hv
  have hz := corner N v c a b Z hv
  rw [cycle N a b c] at hy
  rw [cycle N b c a,cycle N a b c] at hz
  rw [show det3 N X (c-a) = -det3 N X (a-c) by vnorm] at hx
  rw [show det3 N Y (a-b) = -det3 N Y (b-a) by vnorm] at hy
  rw [show det3 N Z (b-c) = -det3 N Z (c-b) by vnorm] at hz
  have hs (i j k : Vec3) : dot3 v (i+j+k) = dot3 v i + dot3 v j + dot3 v k := by vnorm
  rw [hp,zero_add,hd,hs,hs]
  unfold flow
  linear_combination (hx + hy + hz) / 6

end
end SteinitzPrism.Mesh.Motion
