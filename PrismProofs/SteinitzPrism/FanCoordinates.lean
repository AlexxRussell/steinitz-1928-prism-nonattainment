module

public import PrismProofs.SteinitzPrism.LimitConclusion

@[expose] public section

/-! Coordinates for a face triangle and the tetrahedron it spans with a
point strictly inside the body. -/
namespace SteinitzPrism.Mesh.Closure.Tiling
noncomputable section
open SphereProof
variable {a b c x y z N : Vec3} {r : ℝ}

def total (u : Vec3) := u.1 + u.2.1 + u.2.2
def positive (u : Vec3) := 0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2
def nonneg (u : Vec3) := 0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2

def blend (a b c u : Vec3) := u.1 • a + u.2.1 • b + u.2.2 • c
def cone (z a b c u : Vec3) := z + blend (a-z) (b-z) (c-z) u

def cramer (a b c x : Vec3) : Vec3 :=
  (det3 x b c / det3 a b c,det3 x c a / det3 a b c,det3 x a b / det3 a b c)

theorem coefficient_id (a b c x : Vec3) :
    det3 x b c • a + det3 x c a • b + det3 x a b • c = det3 a b c • x := by
  ext <;> simp only [det3,dot3,cross3,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem blend_cramer (hd : det3 a b c ≠ 0) (x : Vec3) :
    blend a b c (cramer a b c x) = x := by
  simp only [blend,cramer,div_eq_inv_mul,mul_smul,← smul_add,coefficient_id]
  rw [inv_smul_smul₀ hd]

theorem det_first (a b c u : Vec3) : det3 (blend a b c u) b c = u.1 * det3 a b c := by
  rw [d_rot,blend,d_radd,d_radd,d_rsmul,d_rsmul,d_rsmul,d_same,
    d_rot b c b,d_same,← d_rot a b c]
  ring

theorem cramer_blend (hd : det3 a b c ≠ 0) (u : Vec3) : cramer a b c (blend a b c u) = u := by
  have hb : blend a b c u = blend b c a (u.2.1,u.2.2,u.1) := by
    simp only [blend]; abel
  have hc : blend a b c u = blend c a b (u.2.2,u.1,u.2.1) := by
    simp only [blend]; abel
  unfold cramer
  rw [det_first,hb,det_first,← hb,hc,det_first,← d_rot a b c,d_rot c a b,
    mul_div_cancel_right₀ _ hd,mul_div_cancel_right₀ _ hd,mul_div_cancel_right₀ _ hd]

theorem dot_blend (N a b c u : Vec3) :
    dot3 N (blend a b c u) = u.1 * dot3 N a + u.2.1 * dot3 N b + u.2.2 * dot3 N c := by
  simp only [blend,dot_add,dot_smul]

theorem dot_cone (N z a b c u : Vec3) :
    dot3 N (cone z a b c u) = (1-total u)*dot3 N z + dot3 N (blend a b c u) := by
  simp only [cone,dot_add,dot_blend,dot_sub,total]
  ring

theorem blend_on (ha : dot3 N a = r) (hb : dot3 N b = r) (hc : dot3 N c = r) (u : Vec3) :
    dot3 N (blend a b c u) = total u * r := by
  rw [dot_blend,ha,hb,hc,total,add_mul,add_mul]

theorem cone_on (ha : dot3 N a = r) (hb : dot3 N b = r) (hc : dot3 N c = r) (u z : Vec3) :
    dot3 N (cone z a b c u) = (1-total u)*dot3 N z + total u * r := by
  rw [dot_cone,blend_on ha hb hc]

theorem cone_blend (z a b c u : Vec3) :
    cone z a b c u = (1-total u) • z + blend a b c u := by
  ext <;> simp [cone,total,blend] <;> ring

theorem cone_face {u : Vec3} (hu : total u = 1) (z a b c : Vec3) :
    cone z a b c u = blend a b c u := by
  rw [cone_blend,hu,sub_self,zero_smul,zero_add]

theorem in_plane (hn : dot3 N N = 1) (ha : dot3 N a = r) (hb : dot3 N b = r)
    (hc : dot3 N c = r) (ht : 0 < det3 N (b-a) (c-b)) (hx : dot3 N x = r) :
    ∃ u, total u = 1 ∧ x = blend a b c u := by
  let z := a - N
  have hz : dot3 N z = r - 1 := by rw [show z = a - N from rfl,dot_sub,ha,hn]
  have hd : det3 (a-z) (b-z) (c-z) ≠ 0 := by
    rw [cone_det _ _ _ _ _ _ hn ha hb hc,hz,sub_sub_cancel,one_mul]
    exact ht.ne'
  let u := cramer (a-z) (b-z) (c-z) (x-z)
  have he : cone z a b c u = x := by
    unfold cone u
    rw [blend_cramer hd,add_sub_cancel]
  have hm := cone_on ha hb hc u z
  rw [he,hx,hz] at hm
  have hu : total u = 1 := by linarith only [hm]
  exact ⟨u,hu,he.symm.trans (cone_face hu _ _ _ _)⟩

theorem blend_bound {u : Vec3} (hu : nonneg u) (ha : dot3 N a ≤ r)
    (hb : dot3 N b ≤ r) (hc : dot3 N c ≤ r) :
    dot3 N (blend a b c u) ≤ total u * r := by
  rw [dot_blend,total,add_mul,add_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hu.1)
    (mul_le_mul_of_nonneg_left hb hu.2.1)) (mul_le_mul_of_nonneg_left hc hu.2.2)

theorem blend_tight {u : Vec3} (hu : positive u) (ha : dot3 N a ≤ r)
    (hb : dot3 N b ≤ r) (hc : dot3 N c ≤ r)
    (he : dot3 N (blend a b c u) = total u * r) :
    dot3 N a = r ∧ dot3 N b = r ∧ dot3 N c = r := by
  rw [dot_blend,total,add_mul,add_mul] at he
  have h1 := mul_le_mul_of_nonneg_left ha hu.1.le
  have h2 := mul_le_mul_of_nonneg_left hb hu.2.1.le
  have h3 := mul_le_mul_of_nonneg_left hc hu.2.2.le
  refine ⟨?_,?_,?_⟩
  · exact (mul_right_inj' hu.1.ne').mp (by linarith only [h1,h2,h3,he])
  · exact (mul_right_inj' hu.2.1.ne').mp (by linarith only [h1,h2,h3,he])
  · exact (mul_right_inj' hu.2.2.ne').mp (by linarith only [h1,h2,h3,he])

end
end SteinitzPrism.Mesh.Closure.Tiling
