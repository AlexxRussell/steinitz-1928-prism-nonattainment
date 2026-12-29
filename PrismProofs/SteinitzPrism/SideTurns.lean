module

public import PrismProofs.SteinitzPrism.SideChart

@[expose] public section

/-! Four strict turns and the position of the contact point. -/
namespace SteinitzPrism.Mesh.Side.Quad
open Basic
noncomputable section
variable {r : Quad}

theorem tangent_det (h : Good r) (x y : Vec3) (hx : dot3 r.N x = 0) (hy : dot3 r.N y = 0) :
    det3 r.N x y = r.D * (dot3 r.e x * dot3 r.f y - dot3 r.e y * dot3 r.f x) := by
  have h1 := Cap.identity r.N r.e r.f r.U r.V h.unit (Uperp h) (Vperp h)
  rw [eU h,fV h,eV,fU,one_mul,zero_mul,sub_zero] at h1
  have h2 := Cap.identity r.N r.e r.f x y h.unit hx hy
  rw [← h2,← mul_assoc,mul_comm r.D]
  change det3 r.N x y = (det3 r.N r.e r.f * det3 r.N r.U r.V) * _
  rw [h1,one_mul]

theorem value_a (r : Quad) (z : Vec3) : dot3 z r.a = dot3 z r.O - dot3 z r.U - dot3 z r.V + dot3 z r.W := by
  simp only [O,U,V,W,dot_scale,dot_add,dot_sub]
  ring

theorem value_b (r : Quad) (z : Vec3) : dot3 z r.b = dot3 z r.O + dot3 z r.U - dot3 z r.V - dot3 z r.W := by
  simp only [O,U,V,W,dot_scale,dot_add,dot_sub]
  ring

theorem value_c (r : Quad) (z : Vec3) : dot3 z r.c = dot3 z r.O + dot3 z r.U + dot3 z r.V + dot3 z r.W := by
  simp only [O,U,V,W,dot_scale,dot_add,dot_sub]
  ring

theorem value_d (r : Quad) (z : Vec3) : dot3 z r.d = dot3 z r.O - dot3 z r.U + dot3 z r.V - dot3 z r.W := by
  simp only [O,U,V,W,dot_scale,dot_add,dot_sub]
  ring

theorem turn_abc (h : Good r) :
    det3 r.N (r.b - r.a) (r.c - r.a) = 4 * r.D * (1 - r.p + r.q) := by
  rw [tangent_det h _ _ (by rw [dot_sub,h.pb,h.pa,sub_self]) (by rw [dot_sub,h.pc,h.pa,sub_self])]
  simp only [dot_sub,value_a,value_b,value_c,eU h,fV h,eV,fU,p,q]
  ring

theorem turn_bcd (h : Good r) :
    det3 r.N (r.c - r.b) (r.d - r.b) = 4 * r.D * (1 + r.p + r.q) := by
  rw [tangent_det h _ _ (by rw [dot_sub,h.pc,h.pb,sub_self]) (by rw [dot_sub,h.pd,h.pb,sub_self])]
  simp only [dot_sub,value_b,value_c,value_d,eU h,fV h,eV,fU,p,q]
  ring

theorem turn_cda (h : Good r) :
    det3 r.N (r.d - r.c) (r.a - r.c) = 4 * r.D * (1 + r.p - r.q) := by
  rw [tangent_det h _ _ (by rw [dot_sub,h.pd,h.pc,sub_self]) (by rw [dot_sub,h.pa,h.pc,sub_self])]
  simp only [dot_sub,value_c,value_d,value_a,eU h,fV h,eV,fU,p,q]
  ring

theorem turn_dab (h : Good r) :
    det3 r.N (r.a - r.d) (r.b - r.d) = 4 * r.D * (1 - r.p - r.q) := by
  rw [tangent_det h _ _ (by rw [dot_sub,h.pa,h.pd,sub_self]) (by rw [dot_sub,h.pb,h.pd,sub_self])]
  simp only [dot_sub,value_d,value_a,value_b,eU h,fV h,eV,fU,p,q]
  ring

theorem inside (h : Good r) : |r.p| + |r.q| < 1 := by
  have h1 := pos_of_mul_pos_right ((turn_abc h) ▸ h.abc : 0 < 4 * r.D * (1 - r.p + r.q))
    (mul_nonneg (by norm_num) (jac_pos h).le)
  have h2 := pos_of_mul_pos_right ((turn_bcd h) ▸ h.bcd : 0 < 4 * r.D * (1 + r.p + r.q))
    (mul_nonneg (by norm_num) (jac_pos h).le)
  have h3 := pos_of_mul_pos_right ((turn_cda h) ▸ h.cda : 0 < 4 * r.D * (1 + r.p - r.q))
    (mul_nonneg (by norm_num) (jac_pos h).le)
  have h4 := pos_of_mul_pos_right ((turn_dab h) ▸ h.dab : 0 < 4 * r.D * (1 - r.p - r.q))
    (mul_nonneg (by norm_num) (jac_pos h).le)
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith only [h1,h2,h3,h4]

theorem acd_eq (N a c d : Vec3) :
    det3 N (c - a) (d - a) = det3 N (d - c) (a - c) := by
  simp only [det3,dot3,cross3,Prod.fst_sub,Prod.snd_sub]
  ring

theorem centroid_dot (h : Good r) (hc : r.Balance) (z : Vec3) :
    dot3 z r.N = dot3 z r.O + (r.q * dot3 z r.U + r.p * dot3 z r.V) / 3 := by
  have he := congrArg (fun y => dot3 z y) hc
  change dot3 z (triMom r.N r.a r.b r.c + triMom r.N r.a r.c r.d) =
    dot3 z (r.F • r.N) at he
  simp only [triMom,dot_add,dot_scale,volEdge,turn_abc h,acd_eq r.N r.a r.c r.d,
    turn_cda h,area_diagonal,value_a,value_b,value_c,value_d] at he
  have hw := coords h r.W z
  rw [Wperp h,mul_zero,zero_add] at hw
  change dot3 z r.W = dot3 z r.U * r.p + dot3 z r.V * r.q at hw
  rw [hw] at he
  apply mul_left_cancel₀ (jac_pos h).ne'
  linarith only [he]

theorem eO (h : Good r) (hc : r.Balance) : dot3 r.e r.O = -r.q / 3 := by
  have he := centroid_dot h hc r.e
  rw [eN,eU h,eV] at he
  linarith only [he]

theorem fO (h : Good r) (hc : r.Balance) : dot3 r.f r.O = -r.p / 3 := by
  have he := centroid_dot h hc r.f
  rw [fN,fU,fV h] at he
  linarith only [he]

theorem pair_a (h : Good r) (hc : r.Balance) :
    dot3 r.e r.a = -1 + r.p - r.q / 3 ∧ dot3 r.f r.a = -1 + r.q - r.p / 3 := by
  rw [value_a,value_a,eU h,eV,eO h hc,fU,fV h,fO h hc]
  unfold p q
  constructor <;> ring

theorem pair_b (h : Good r) (hc : r.Balance) :
    dot3 r.e r.b = 1 - r.p - r.q / 3 ∧ dot3 r.f r.b = -1 - r.q - r.p / 3 := by
  rw [value_b,value_b,eU h,eV,eO h hc,fU,fV h,fO h hc]
  unfold p q
  constructor <;> ring

theorem pair_c (h : Good r) (hc : r.Balance) :
    dot3 r.e r.c = 1 + r.p - r.q / 3 ∧ dot3 r.f r.c = 1 + r.q - r.p / 3 := by
  rw [value_c,value_c,eU h,eV,eO h hc,fU,fV h,fO h hc]
  unfold p q
  constructor <;> ring

theorem pair_d (h : Good r) (hc : r.Balance) :
    dot3 r.e r.d = -1 - r.p - r.q / 3 ∧ dot3 r.f r.d = 1 - r.q - r.p / 3 := by
  rw [value_d,value_d,eU h,eV,eO h hc,fU,fV h,fO h hc]
  unfold p q
  constructor <;> ring


end
end SteinitzPrism.Mesh.Side.Quad
