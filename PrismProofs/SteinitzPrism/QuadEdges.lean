module

public import PrismProofs.SteinitzPrism.SideTurns
public import PrismProofs.SteinitzPrism.SideEdge
public import PrismProofs.SteinitzPrism.PrismGeometry

@[expose] public section

/-! The four edge formulas in the common side coordinates. -/
namespace SteinitzPrism.Mesh.Side.Quad
open Basic
noncomputable section
variable {r : Quad}

theorem plane_det (h : Good r) {a b : Vec3} (ha : dot3 r.N a = 1) (hb : dot3 r.N b = 1) :
    det3 r.N a b = r.D * (dot3 r.e a * dot3 r.f b - dot3 r.e b * dot3 r.f a) := by
  have he := tangent_det h (a-r.N) (b-r.N) (by rw [dot_sub,ha,h.unit,sub_self])
    (by rw [dot_sub,hb,h.unit,sub_self])
  rw [dot_sub,dot_sub,dot_sub,dot_sub,eN,fN,sub_zero,sub_zero,sub_zero,sub_zero] at he
  rw [← he]
  simp only [det3,dot3,cross3,Prod.fst_sub,Prod.snd_sub]
  ring

theorem unit_width (h : Good r) : -1 < r.p ∧ r.p < 1 ∧ -1 < r.q ∧ r.q < 1 := by
  have he := inside h
  have hp : |r.p| < 1 := by linarith only [he,abs_nonneg r.q]
  have hq : |r.q| < 1 := by linarith only [he,abs_nonneg r.p]
  exact ⟨(abs_lt.mp hp).1,(abs_lt.mp hp).2,abs_lt.mp hq⟩

def combination (r : Quad) (u v : ℝ) := u • r.e + v • r.f

theorem combine (h : Good r) {x y : Vec3} {u v z : ℝ} (hx : dot3 r.N x = 1)
    (hy : dot3 r.N y = 1) (hz : 0 < z) (ha : dot3 r.e x * dot3 r.f y - dot3 r.e y * dot3 r.f x = 2*z)
    (hl : u * dot3 r.e x + v * dot3 r.f x = z) (hr : u * dot3 r.e y + v * dot3 r.f y = z) :
    Edge r.N x y (r.combination u v) r.D z := by
  refine ⟨h.unit,hx,hy,jac_pos h,hz,?_,?_,?_,?_⟩
  · rw [plane_det h hx hy,ha]
    ring
  · rw [combination,dot_add,dot_scale,dot_scale,dot_symm r.N r.e,dot_symm r.N r.f,eN,fN]
    ring
  · rw [combination,dot_left_add,dot_left_scale,dot_left_scale,hl]
  · rw [combination,dot_left_add,dot_left_scale,dot_left_scale,hr]

def lower (r : Quad) := r.combination (-r.q) (-(1-r.p))

theorem lower_pos (h : Good r) : 0 < am r.p r.q := by
  obtain ⟨a,b,c,d⟩ := unit_width h
  have hp : 0 < 1-r.p := by linarith
  have hm : 0 < 3+r.p := by linarith
  unfold am a_q
  linarith only [mul_pos hp hm,sq_nonneg r.q]

theorem lower_edge (h : Good r) (hc : r.Balance) :
    Edge r.N r.a r.b r.lower r.D (am r.p r.q) := by
  have a := pair_a h hc
  have b := pair_b h hc
  unfold lower
  apply combine h h.pa h.pb (lower_pos h)
  · rw [a.1,b.2,b.1,a.2]
    unfold am a_q
    ring
  · rw [a.1,a.2]
    unfold am a_q
    ring
  · rw [b.1,b.2]
    unfold am a_q
    ring

def right (r : Quad) := r.combination (1+r.q) (-r.p)

theorem right_pos (h : Good r) : 0 < bp r.p r.q := by
  obtain ⟨a,b,c,d⟩ := unit_width h
  have hp : 0 < 1+r.q := by linarith
  have hm : 0 < 3-r.q := by linarith
  unfold bp
  linarith only [mul_pos hp hm,sq_nonneg r.p]

theorem right_edge (h : Good r) (hc : r.Balance) :
    Edge r.N r.b r.c r.right r.D (bp r.p r.q) := by
  have a := pair_b h hc
  have b := pair_c h hc
  unfold right
  apply combine h h.pb h.pc (right_pos h)
  · rw [a.1,b.2,b.1,a.2]
    unfold bp
    ring
  · rw [a.1,a.2]
    unfold bp
    ring
  · rw [b.1,b.2]
    unfold bp
    ring

def upper (r : Quad) := r.combination (-r.q) (1+r.p)

theorem upper_pos (h : Good r) : 0 < ap r.p r.q := by
  obtain ⟨a,b,c,d⟩ := unit_width h
  have hp : 0 < 1+r.p := by linarith
  have hm : 0 < 3-r.p := by linarith
  unfold ap a_q
  linarith only [mul_pos hp hm,sq_nonneg r.q]

theorem upper_edge (h : Good r) (hc : r.Balance) :
    Edge r.N r.c r.d r.upper r.D (ap r.p r.q) := by
  have a := pair_c h hc
  have b := pair_d h hc
  unfold upper
  apply combine h h.pc h.pd (upper_pos h)
  · rw [a.1,b.2,b.1,a.2]
    unfold ap a_q
    ring
  · rw [a.1,a.2]
    unfold ap a_q
    ring
  · rw [b.1,b.2]
    unfold ap a_q
    ring

def left (r : Quad) := r.combination (-(1-r.q)) (-r.p)

theorem left_pos (h : Good r) : 0 < bm r.p r.q := by
  obtain ⟨a,b,c,d⟩ := unit_width h
  have hp : 0 < 1-r.q := by linarith
  have hm : 0 < 3+r.q := by linarith
  unfold bm
  linarith only [mul_pos hp hm,sq_nonneg r.p]

theorem left_edge (h : Good r) (hc : r.Balance) :
    Edge r.N r.d r.a r.left r.D (bm r.p r.q) := by
  have a := pair_d h hc
  have b := pair_a h hc
  unfold left
  apply combine h h.pd h.pa (left_pos h)
  · rw [a.1,b.2,b.1,a.2]
    unfold bm
    ring
  · rw [a.1,a.2]
    unfold bm
    ring
  · rw [b.1,b.2]
    unfold bm
    ring


def data (r : Quad) (B : ℝ) : SignedFaceVars :=
  {p:=r.p,q:=r.q,u:=dot3 r.e r.e,w:=dot3 r.f r.f,v:=dot3 r.e r.f,B:=B}

theorem combo_square (r : Quad) (s t : ℝ) :
    dot3 (r.combination s t) (r.combination s t) =
    s^2 * dot3 r.e r.e + t^2 * dot3 r.f r.f + 2*s*t * dot3 r.e r.f := by
  simp only [combination,dot_add,dot_scale,dot_left_add,dot_left_scale,dot_symm r.f r.e]
  ring

theorem upper_square (r : Quad) (B : ℝ) :
    dot3 r.upper r.upper = (r.data B).Ntp := by
  rw [upper,combo_square]
  simp only [data,SignedFaceVars.Ntp]
  ring

theorem lower_square (r : Quad) (B : ℝ) :
    dot3 r.lower r.lower = (r.data B).Ntm := by
  rw [lower,combo_square]
  simp only [data,SignedFaceVars.Ntm]
  ring

theorem right_square (r : Quad) (B : ℝ) :
    dot3 r.right r.right = (r.data B).Nsp := by
  rw [right,combo_square]
  simp only [data,SignedFaceVars.Nsp]
  ring

theorem left_square (r : Quad) (B : ℝ) :
    dot3 r.left r.left = (r.data B).Nsm := by
  rw [left,combo_square]
  simp only [data,SignedFaceVars.Nsm]
  ring

end
end SteinitzPrism.Mesh.Side.Quad
