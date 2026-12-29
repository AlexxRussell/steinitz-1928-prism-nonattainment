module

public import PrismProofs.SteinitzPrism.LimitSize

@[expose] public section

namespace SteinitzPrism.Mesh.Closure
noncomputable section
open SphereProof
variable {n : ℕ} {P : Planes n}

def moved (P : Planes n) (t : ℝ) (z : Vec3) :=
  atLevel P (t • P.level + shift P z)

theorem vertex_moved (h : OpenPrism P) (t : ℝ) (z : Vec3) (s : Bool) (i : Fin n) :
    vertex (moved P t z) s i = t • vertex P s i + z := by
  change V P (t • P.level + shift P z) s i = _
  rw [V_add,V_smul,V_shift h]
  rfl

theorem volume_moved (h : OpenPrism P) (t : ℝ) (z : Vec3) :
    volume (moved P t z) = t^3 * volume P := by
  rw [moved,← vol,moved_T h,moved_pair h]
  change t*(t^2*T P P.level P.level P.level)/3 = t^3*volume (atLevel P P.level)
  rw [← vol]
  ring

structure UnitCopy (P Q : Planes n) : Prop where
  similarity : ∃ t : ℝ, 0 < t ∧ ∃ z : Vec3, Q = moved P t z
  open_prism : OpenPrism Q
  center : Inside Q 0
  unitVol : volume Q = 1
  ratio : quotient Q = quotient P
  anchor : ∃ i : Fin n, i.val = 0 ∧ vertex Q true i = 0

theorem unit_copy (h : OpenPrism P) : ∃ Q, UnitCopy P Q := by
  let t := (volume P)⁻¹ ^ ((↑(3 : ℕ) : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr h.volume_pos) _
  let i : Fin n := ⟨0,lt_of_lt_of_le (by decide) h.hn⟩
  let z := -(t • vertex P true i)
  have ho : OpenPrism (moved P t z) := moved_open h ht z
  refine ⟨moved P t z, ⟨t,ht,z,rfl⟩,ho,?_,?_,moved_quotient h ht z,⟨i,rfl,?_⟩⟩
  · have v := vertex_inside ho true i
    rw [vertex_moved h,show t • vertex P true i + z = 0 from add_neg_cancel _] at v
    exact v
  · have ht3 : t^3 = (volume P)⁻¹ :=
      Real.rpow_inv_natCast_pow (inv_pos.mpr h.volume_pos).le (by decide)
    rw [volume_moved h,ht3,inv_mul_cancel₀ h.volume_pos.ne']
  · rw [vertex_moved h]
    exact add_neg_cancel _

end
end SteinitzPrism.Mesh.Closure
