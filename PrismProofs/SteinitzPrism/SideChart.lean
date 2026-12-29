module

public import PrismProofs.SteinitzPrism.SideCorners

@[expose] public section

/-! Bilinear coordinates and the dual frame of one quadrilateral. -/
namespace SteinitzPrism.Mesh.Side.Quad
open Basic
noncomputable section

def F (r : Quad) := volEdge r.N (r.c - r.a) (r.d - r.b)
def O (r : Quad) : Vec3 := (1/4 : ℝ) • (r.a + r.b + r.c + r.d)
def U (r : Quad) : Vec3 := (1/4 : ℝ) • (r.b + r.c - r.a - r.d)
def V (r : Quad) : Vec3 := (1/4 : ℝ) • (r.c + r.d - r.a - r.b)
def W (r : Quad) : Vec3 := (1/4 : ℝ) • (r.a + r.c - r.b - r.d)
def D (r : Quad) := det3 r.N r.U r.V
def e (r : Quad) : Vec3 := r.D⁻¹ • cross3 r.V r.N
def f (r : Quad) : Vec3 := r.D⁻¹ • cross3 r.N r.U
def p (r : Quad) := dot3 r.e r.W
def q (r : Quad) := dot3 r.f r.W
def Balance (r : Quad) : Prop :=
  triMom r.N r.a r.b r.c + triMom r.N r.a r.c r.d = r.F • r.N

variable {r : Quad}

theorem area_diagonal (r : Quad) : r.F = 4 * r.D := by
  simp only [F,D,U,V,volEdge,det3,dot3,cross3,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem area_triangles (r : Quad) :
    r.F = (det3 r.N (r.b - r.a) (r.c - r.a) + det3 r.N (r.d - r.c) (r.a - r.c)) / 2 := by
  simp only [F,volEdge,det3,dot3,cross3,Prod.fst_sub,Prod.snd_sub]
  ring

theorem area_pos (h : Good r) : 0 < r.F := by
  rw [area_triangles]
  exact half_pos (add_pos h.abc h.cda)

theorem jac_pos (h : Good r) : 0 < r.D := by
  linarith only [area_pos h,area_diagonal r]

theorem Uperp (h : Good r) : dot3 r.N r.U = 0 := by
  rw [U,dot_scale,dot_sub,dot_sub,dot_add,h.pa,h.pb,h.pc,h.pd]
  norm_num

theorem Vperp (h : Good r) : dot3 r.N r.V = 0 := by
  rw [V,dot_scale,dot_sub,dot_sub,dot_add,h.pa,h.pb,h.pc,h.pd]
  norm_num

theorem Wperp (h : Good r) : dot3 r.N r.W = 0 := by
  rw [W,dot_scale,dot_sub,dot_sub,dot_add,h.pa,h.pb,h.pc,h.pd]
  norm_num

theorem dot_e (r : Quad) (x : Vec3) : dot3 r.e x = det3 r.N x r.V / r.D := by
  rw [dot_symm,e,dot_scale,div_eq_inv_mul]
  exact congrArg (fun t => r.D⁻¹ * t) (cyclic r.N x r.V).symm

theorem dot_f (r : Quad) (x : Vec3) : dot3 r.f x = det3 r.N r.U x / r.D := by
  rw [dot_symm,f,dot_scale,div_eq_inv_mul]
  exact congrArg (fun t => r.D⁻¹ * t) (cyclic x r.N r.U)

theorem repeated (x y : Vec3) : det3 x x y = 0 ∧ det3 x y x = 0 ∧ det3 y x x = 0 := by
  unfold det3 dot3 cross3
  constructor
  · ring
  constructor <;> ring

theorem eN (r : Quad) : dot3 r.e r.N = 0 := by rw [dot_e,(repeated _ _).1,zero_div]
theorem fN (r : Quad) : dot3 r.f r.N = 0 := by rw [dot_f,(repeated _ _).2.1,zero_div]
theorem eV (r : Quad) : dot3 r.e r.V = 0 := by rw [dot_e,(repeated _ _).2.2,zero_div]
theorem fU (r : Quad) : dot3 r.f r.U = 0 := by rw [dot_f,(repeated _ _).2.2,zero_div]
theorem eU (h : Good r) : dot3 r.e r.U = 1 := by rw [dot_e]; exact div_self (jac_pos h).ne'
theorem fV (h : Good r) : dot3 r.f r.V = 1 := by rw [dot_f]; exact div_self (jac_pos h).ne'

theorem adjugate (N U V x : Vec3) :
    det3 N U V • x = dot3 N x • cross3 U V + dot3 U x • cross3 V N + dot3 V x • cross3 N U := by
  ext <;> simp only [det3,dot3,cross3,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] <;> ring

theorem cross_eq (h : Good r) : cross3 r.U r.V = r.D • r.N := by
  have he := adjugate r.N r.U r.V r.N
  rw [h.unit,dot_symm r.U,dot_symm r.V,Uperp h,Vperp h,one_smul,zero_smul,zero_smul,
    add_zero,add_zero] at he
  exact he.symm

theorem cross_sq (h : Good r) :
    dot3 (cross3 r.U r.V) (cross3 r.U r.V) = (r.F/4)^2 := by
  rw [cross_eq h,dot_scale,dot_symm,dot_scale,h.unit,area_diagonal]
  ring

theorem frame (h : Good r) (x : Vec3) :
    x = dot3 r.N x • r.N + dot3 r.U x • r.e + dot3 r.V x • r.f := by
  have hd := (jac_pos h).ne'
  have he := adjugate r.N r.U r.V x
  rw [cross_eq h] at he
  have h2 := congrArg (fun y : Vec3 => r.D⁻¹ • y) he
  change r.D⁻¹ • (r.D • x) = r.D⁻¹ • _ at h2
  rw [inv_smul_smul₀ hd,smul_add,smul_add,smul_comm _ (dot3 r.N x),inv_smul_smul₀ hd,
    smul_comm _ (dot3 r.U x),smul_comm _ (dot3 r.V x)] at h2
  exact h2

theorem coords (h : Good r) (x y : Vec3) :
    dot3 y x = dot3 y r.N * dot3 r.N x + dot3 y r.U * dot3 r.e x + dot3 y r.V * dot3 r.f x := by
  calc
    _ = dot3 (dot3 r.N y • r.N + dot3 r.U y • r.e + dot3 r.V y • r.f) x := by
      exact congrArg (fun z => dot3 z x) (frame h y)
    _ = _ := by
      rw [dot_symm,dot_add,dot_add,dot_scale,dot_scale,dot_scale,dot_symm x r.e,
        dot_symm x r.f,dot_symm x r.N,dot_symm y r.N,dot_symm y r.U,dot_symm y r.V]

theorem p_det (h : Good r) : det3 r.N r.W r.V = r.D * r.p := by
  rw [p,dot_e,mul_div_cancel₀ _ (jac_pos h).ne']

theorem q_det (h : Good r) : det3 r.N r.U r.W = r.D * r.q := by
  rw [q,dot_f,mul_div_cancel₀ _ (jac_pos h).ne']

end
end SteinitzPrism.Mesh.Side.Quad
