module

public import PrismProofs.SteinitzPrism.VarBoundary
public import PrismProofs.SteinitzPrism.VarEdgeSignCap

@[expose] public section

/-! The normal components of the endpoint derivatives give the same
symmetric edge form when the edge is viewed from both incident faces. -/
namespace SteinitzPrism.Mesh.Motion
noncomputable section

def join (N M v w a b : Vec3) :=
  let c := dot3 N M
  Real.sqrt (dot3 (b-a) (b-a)) / Real.sqrt (1 - c ^ 2) *
    (2 * edgeMean a b v w - c * (edgeMean a b v v + edgeMean a b w w))

theorem swap_join (N M v w a b : Vec3) : join N M v w b a = join N M v w a b := by
  have he (z y : Vec3) : edgeMean b a z y = edgeMean a b z y := by
    unfold edgeMean
    ring
  have hd : dot3 (a-b) (a-b) = dot3 (b-a) (b-a) := by vnorm
  simp only [join,he,hd]

theorem flow_zero (N a b X Y : Vec3) : flow N 0 a b X Y = 0 := by
  have h (x : Vec3) : dot3 0 x = 0 := by vnorm
  simp only [flow,h,mul_zero,zero_add,zero_mul,zero_div]

theorem point (N M X : Vec3) (hN : dot3 N N = 1) :
    det3 N X (cross3 N M) = dot3 M X - dot3 N M * dot3 N X := by
  linear_combination (norm := vnorm) dot3 M X * hN

theorem flow_pair (N M v w a b X Y : Vec3)
    (hN : dot3 N N = 1) (hM : dot3 M M = 1)
    (hNa : dot3 N a = 1) (hNb : dot3 N b = 1) (hMa : dot3 M a = 1) (hMb : dot3 M b = 1)
    (hnm : dot3 (cross3 N M) (cross3 N M) ≠ 0) (ho : 0 < det3 N a b)
    (nx : dot3 N X = -dot3 v a) (mx : dot3 M X = -dot3 w a)
    (ny : dot3 N Y = -dot3 v b) (my : dot3 M Y = -dot3 w b) :
    flow N v a b X Y + flow M w b a Y X = -join N M v w a b := by
  obtain ⟨k,hk,hdet,hpos⟩ := edge_param N M a b hN hM hNa hNb hMa hMb hnm
  have ht : Real.sqrt (dot3 (b-a) (b-a)) / Real.sqrt (1 - dot3 N M ^ 2) = k := by
    rw [edge_length_ratio N M a b hN hM hNa hNb hMa hMb hnm,abs_of_pos ho,hdet,
        mul_div_cancel_right₀ _ hpos.ne']
  have h1 (U : Vec3) : det3 N U (b-a) = k * (dot3 M U - dot3 N M * dot3 N U) := by
    rw [hk,← point N M U hN]
    vnorm
  have h2 (U : Vec3) : det3 M U (a-b) = k * (dot3 N U - dot3 N M * dot3 M U) := by
    have hb : a-b = k • cross3 M N := by
      rw [← neg_sub b a,hk]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> vnorm
    rw [hb,show dot3 N M = dot3 M N by vnorm,← point M N U hM]
    vnorm
  simp only [flow,join,edgeMean,ht,h1,h2,nx,mx,ny,my]
  ring

end
end SteinitzPrism.Mesh.Motion
