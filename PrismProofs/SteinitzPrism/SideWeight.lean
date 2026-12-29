module

public import PrismProofs.SteinitzPrism.SideEdge

@[expose] public section

/-! The sine and cotangent weights of an edge, without trigonometric inversion. -/
namespace SteinitzPrism.Mesh.Side
open Basic
noncomputable section

def weight (N M a b : Vec3) :=
  Real.sqrt (dot3 (b-a) (b-a)) / Real.sqrt (1 - dot3 N M ^ 2)

theorem reverse_weight (N M a b : Vec3) : weight N M a b = weight M N b a := by
  have he : dot3 (b-a) (b-a) = dot3 (a-b) (a-b) := by
    simp only [dot3,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [weight,he,dot_symm N,weight]

theorem swap_weight (N M a b : Vec3) : weight N M a b = weight M N a b := by
  rw [weight,dot_symm N,weight]

theorem scalar_weight (D z c S : ℝ) (hd : 0 < D) (hz : 0 < z) (hc : 0 < 1 - c)
    (hs : 0 < S) (he : 1 - c^2 = ((1-c)/z)^2*S) :
    (Real.sqrt ((2*D)^2*S) / Real.sqrt (1-c^2) = D * (z + S/z)) ∧
    c * (Real.sqrt ((2*D)^2*S) / Real.sqrt (1-c^2)) = D * (S/z - z) := by
  have hc2 : (1+c)*z^2 = (1-c)*S := by
    apply mul_left_cancel₀ hc.ne'
    field_simp [hz.ne'] at he
    linarith only [he]
  have hp := div_pos hc hz
  have hr := Real.sqrt_pos.mpr hs
  have hx : Real.sqrt ((2*D)^2*S) / Real.sqrt (1-c^2) = 2*D/((1-c)/z) := by
    rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_pos two_pos hd).le,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
    exact mul_div_mul_right _ _ hr.ne'
  rw [hx]
  constructor
  · field_simp [hc.ne',hz.ne']
    linear_combination hc2
  · field_simp [hc.ne',hz.ne']
    linear_combination hc2

variable {N a b L M : Vec3} {D z : ℝ}
theorem Edge.ratio (h : Edge N a b L D z) (g : Adjacent N a b M) :
    weight N M a b = D * (z + dot3 L L / z) ∧
    dot3 N M * weight N M a b = D * (dot3 L L / z - z) := by
  have hl : 0 < dot3 L L := by
    apply dot_self_pos
    intro he
    have ha := h.la
    rw [he,dot_symm,dot_zero] at ha
    exact h.hz.ne ha
  rw [weight,h.length_sq]
  exact scalar_weight _ _ _ _ h.hd h.hz (h.angle g) hl (h.sine_sq g)

end
end SteinitzPrism.Mesh.Side
