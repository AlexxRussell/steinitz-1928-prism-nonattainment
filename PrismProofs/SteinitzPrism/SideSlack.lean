module

public import PrismProofs.SteinitzPrism.QuadEdges

@[expose] public section

/-! Heights on the two edges opposite the caps. The contact normal
implicitly scales the direction of each pair of affine heights. -/
namespace SteinitzPrism.Mesh.Side
open Basic
noncomputable section

theorem Edge.slack {N a b L M x : Vec3} {D z : ℝ} (h : Edge N a b L D z)
    (g : Adjacent N a b M) (hx : dot3 N x = 1) :
    1 - dot3 M x = (1 - dot3 N M) / z * (z - dot3 L x) := by
  conv_lhs => rw [h.normal g]
  rw [dot_left_add,dot_left_scale,dot_left_scale,hx,mul_sub,div_mul_cancel₀ _ h.hz.ne']
  ring

namespace Quad
variable {r : Quad} {M : Vec3}

def delta (r : Quad) (M : Vec3) := 1 - dot3 r.N M

def upperK (r : Quad) (M : Vec3) := r.delta M / ap r.p r.q * (1 + r.p)

theorem upper_delta (h : Good r) (M : Vec3) :
    r.delta M = r.upperK M * (1 - r.p / 3 + r.q ^ 2 / (3 * (1 + r.p))) := by
  have hp : 0 < (1 + r.p) := by linarith only [(unit_width h).1]
  have ha := upper_pos h
  unfold upperK
  field_simp
  unfold ap a_q
  ring

theorem upper_normal (h : Good r) (hc : r.Balance)
    (g : Adjacent r.N r.c r.d M) :
    let l : Vec3 :=
      (r.f.1 - (r.q / (1 + r.p)) * r.e.1,
       r.f.2.1 - (r.q / (1 + r.p)) * r.e.2.1,
       r.f.2.2 - (r.q / (1 + r.p)) * r.e.2.2)
    M = ((1 - r.delta M) * r.N.1 + r.upperK M * l.1,
         (1 - r.delta M) * r.N.2.1 + r.upperK M * l.2.1,
         (1 - r.delta M) * r.N.2.2 + r.upperK M * l.2.2) := by
  have hp : 0 < (1 + r.p) := by linarith only [(unit_width h).1]
  have ha := upper_pos h
  dsimp only
  refine ((upper_edge h hc).normal g).trans ?_
  ext <;> simp only [upper,combination,upperK,delta,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp <;> ring

theorem height_a (h : Good r) (hc : r.Balance)
    (g : Adjacent r.N r.c r.d M) :
    (1 - dot3 M r.a) / 2 = r.upperK M * (1 - r.q / (1 + r.p)) := by
  have hp : 0 < (1 + r.p) := by linarith only [(unit_width h).1]
  have ha := upper_pos h
  obtain ⟨he,hf⟩ := pair_a h hc
  rw [(upper_edge h hc).slack g h.pa,upper,combination,dot_left_add,
    dot_left_scale,dot_left_scale,he,hf]
  unfold upperK delta
  field_simp
  unfold ap a_q
  ring

theorem height_b (h : Good r) (hc : r.Balance)
    (g : Adjacent r.N r.c r.d M) :
    (1 - dot3 M r.b) / 2 = r.upperK M * (1 + r.q / (1 + r.p)) := by
  have hp : 0 < (1 + r.p) := by linarith only [(unit_width h).1]
  have ha := upper_pos h
  obtain ⟨he,hf⟩ := pair_b h hc
  rw [(upper_edge h hc).slack g h.pb,upper,combination,dot_left_add,
    dot_left_scale,dot_left_scale,he,hf]
  unfold upperK delta
  field_simp
  unfold ap a_q
  ring

def lowerK (r : Quad) (M : Vec3) := r.delta M / am r.p r.q * (1 - r.p)

theorem lower_delta (h : Good r) (M : Vec3) :
    r.delta M = r.lowerK M * (1 + r.p / 3 + r.q ^ 2 / (3 * (1 - r.p))) := by
  have hp : 0 < (1 - r.p) := by linarith only [(unit_width h).2.1]
  have ha := lower_pos h
  unfold lowerK
  field_simp
  unfold am a_q
  ring

theorem lower_normal (h : Good r) (hc : r.Balance)
    (g : Adjacent r.N r.a r.b M) :
    let l : Vec3 :=
      (-r.f.1 - (r.q / (1 - r.p)) * r.e.1,
       -r.f.2.1 - (r.q / (1 - r.p)) * r.e.2.1,
       -r.f.2.2 - (r.q / (1 - r.p)) * r.e.2.2)
    M = ((1 - r.delta M) * r.N.1 + r.lowerK M * l.1,
         (1 - r.delta M) * r.N.2.1 + r.lowerK M * l.2.1,
         (1 - r.delta M) * r.N.2.2 + r.lowerK M * l.2.2) := by
  have hp : 0 < (1 - r.p) := by linarith only [(unit_width h).2.1]
  have ha := lower_pos h
  dsimp only
  refine ((lower_edge h hc).normal g).trans ?_
  ext <;> simp only [lower,combination,lowerK,delta,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp <;> ring

theorem height_c (h : Good r) (hc : r.Balance)
    (g : Adjacent r.N r.a r.b M) :
    (1 - dot3 M r.c) / 2 = r.lowerK M * (1 + r.q / (1 - r.p)) := by
  have hp : 0 < (1 - r.p) := by linarith only [(unit_width h).2.1]
  have ha := lower_pos h
  obtain ⟨he,hf⟩ := pair_c h hc
  rw [(lower_edge h hc).slack g h.pc,lower,combination,dot_left_add,
    dot_left_scale,dot_left_scale,he,hf]
  unfold lowerK delta
  field_simp
  unfold am a_q
  ring

theorem height_d (h : Good r) (hc : r.Balance)
    (g : Adjacent r.N r.a r.b M) :
    (1 - dot3 M r.d) / 2 = r.lowerK M * (1 - r.q / (1 - r.p)) := by
  have hp : 0 < (1 - r.p) := by linarith only [(unit_width h).2.1]
  have ha := lower_pos h
  obtain ⟨he,hf⟩ := pair_d h hc
  rw [(lower_edge h hc).slack g h.pd,lower,combination,dot_left_add,
    dot_left_scale,dot_left_scale,he,hf]
  unfold lowerK delta
  field_simp
  unfold am a_q
  ring

end Quad
end
end SteinitzPrism.Mesh.Side
