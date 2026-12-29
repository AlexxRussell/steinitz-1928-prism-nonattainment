module

public import PrismProofs.SteinitzPrism.SideChart

@[expose] public section

/-! One incidence calculation suffices for all four edges. The plane of
the adjacent face is determined by the two endpoints and one cosine. -/
namespace SteinitzPrism.Mesh.Side
open Basic
noncomputable section

structure Edge (N a b L : Vec3) (D z : ℝ) : Prop where
  hn : dot3 N N = 1
  ha : dot3 N a = 1
  hb : dot3 N b = 1
  hd : 0 < D
  hz : 0 < z
  ht : det3 N a b = 2 * D * z
  perp : dot3 N L = 0
  la : dot3 L a = z
  lb : dot3 L b = z

structure Adjacent (N a b M : Vec3) : Prop where
  unit : dot3 M M = 1
  ma : dot3 M a = 1
  mb : dot3 M b = 1
  ne : M ≠ N

theorem dot_self_zero {x : Vec3} (h : dot3 x x = 0) : x = 0 := by
  unfold dot3 at h
  have hx : x.1 = 0 := by nlinarith only [h,sq_nonneg x.2.1,sq_nonneg x.2.2]
  have hy : x.2.1 = 0 := by nlinarith only [h,sq_nonneg x.1,sq_nonneg x.2.2]
  have hz : x.2.2 = 0 := by nlinarith only [h,sq_nonneg x.1,sq_nonneg x.2.1]
  exact Prod.ext hx (Prod.ext hy hz)

theorem dot_self_pos {x : Vec3} (h : x ≠ 0) : 0 < dot3 x x := by
  have hn : 0 ≤ dot3 x x := by
    unfold dot3
    nlinarith only [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2]
  exact hn.lt_of_ne (fun he => h (dot_self_zero he.symm))

theorem dot_left_scale (t : ℝ) (x y : Vec3) : dot3 (t • x) y = t * dot3 x y := by
  rw [dot_symm,dot_scale,dot_symm]

theorem dot_left_add (x y z : Vec3) : dot3 (x + y) z = dot3 x z + dot3 y z := by
  rw [dot_symm,dot_add,dot_symm z,dot_symm z]

namespace Edge
variable {N a b L M : Vec3} {D z : ℝ}

theorem angle (h : Edge N a b L D z) (g : Adjacent N a b M) : 0 < 1 - dot3 N M := by
  have hu := dot_self_pos (sub_ne_zero.mpr g.ne)
  rw [dot_sub,dot_symm (M-N) M,dot_symm (M-N) N,dot_sub,dot_sub,h.hn,g.unit,dot_symm M] at hu
  linarith only [hu]

theorem unique (h : Edge N a b L D z) {x y : Vec3} (hn : dot3 N x = dot3 N y)
    (ha : dot3 a x = dot3 a y) (hb : dot3 b x = dot3 b y) : x = y := by
  have hz : det3 N a b ≠ 0 := by rw [h.ht]; exact (mul_pos (mul_pos two_pos h.hd) h.hz).ne'
  have he := Quad.adjugate N a b x
  rw [hn,ha,hb,← Quad.adjugate] at he
  exact (smul_right_injective _ hz) he

theorem normal (h : Edge N a b L D z) (g : Adjacent N a b M) :
    M = dot3 N M • N + ((1 - dot3 N M) / z) • L := by
  apply h.unique
  · rw [dot_add,dot_scale,dot_scale,h.hn,h.perp,mul_one,mul_zero,add_zero]
  · rw [dot_add,dot_scale,dot_scale,dot_symm a M,g.ma,dot_symm a N,h.ha,
      dot_symm a L,h.la,div_mul_cancel₀ _ h.hz.ne']
    ring
  · rw [dot_add,dot_scale,dot_scale,dot_symm b M,g.mb,dot_symm b N,h.hb,
      dot_symm b L,h.lb,div_mul_cancel₀ _ h.hz.ne']
    ring

theorem reverse_area (h : Edge N a b L D z) (g : Adjacent N a b M) :
    det3 M b a = 2 * D * z := by
  have ht := (h.angle g).ne'
  have he : cross3 a b = ((2 * D * z) / (1 - dot3 N M)) • (N - M) := by
    apply h.unique
    · change det3 N a b = _
      rw [h.ht,dot_scale,dot_sub,h.hn,div_mul_cancel₀ _ ht]
    · change det3 a a b = _
      rw [(Quad.repeated a b).1,dot_scale,dot_sub,dot_symm a N,dot_symm a M,h.ha,g.ma,
        sub_self,mul_zero]
    · change det3 b a b = _
      rw [(Quad.repeated b a).2.1,dot_scale,dot_sub,dot_symm b N,dot_symm b M,h.hb,g.mb,
        sub_self,mul_zero]
  have hs : det3 M b a = -dot3 M (cross3 a b) := by unfold det3 dot3 cross3; ring
  rw [hs,he,dot_scale,dot_sub,dot_symm M N,g.unit]
  linear_combination div_mul_cancel₀ (2*D*z) ht

theorem tangent (h : Edge N a b L D z) : (2 * D) • L = cross3 (b-a) N := by
  have he := Quad.adjugate N a b L
  rw [h.ht,h.perp,dot_symm a,dot_symm b,h.la,h.lb,zero_smul,zero_add,mul_smul,smul_comm (2*D) z] at he
  apply smul_right_injective _ h.hz.ne'
  change z • ((2*D) • L) = z • cross3 (b-a) N
  rw [he]
  simp only [cross3,Prod.fst_sub,Prod.snd_sub]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem length_sq (h : Edge N a b L D z) :
    dot3 (b-a) (b-a) = (2*D)^2 * dot3 L L := by
  have hg (x : Vec3) :
      dot3 (cross3 x N) (cross3 x N) = dot3 x x * dot3 N N - (dot3 N x)^2 := by
    unfold dot3 cross3
    ring
  have he := hg (b-a)
  rw [← h.tangent,dot_scale,dot_left_scale,dot_sub N,h.ha,h.hb,h.hn] at he
  linarith only [he]

theorem sine_sq (h : Edge N a b L D z) (g : Adjacent N a b M) :
    1 - dot3 N M ^ 2 = ((1 - dot3 N M) / z)^2 * dot3 L L := by
  have ha := congrArg (fun x => dot3 x x) (h.normal g)
  change dot3 M M = dot3 _ _ at ha
  rw [g.unit,dot_add,dot_scale,dot_scale,dot_left_add,dot_left_add,
    dot_left_scale,dot_left_scale,dot_left_scale,dot_left_scale,h.perp,dot_symm L N,h.perp,h.hn] at ha
  linarith only [ha]

end Edge
end
end SteinitzPrism.Mesh.Side
