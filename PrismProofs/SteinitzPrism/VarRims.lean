module

public import PrismProofs.SteinitzPrism.VarPair

@[expose] public section

namespace SteinitzPrism.Mesh.Motion
noncomputable section
variable {n : ℕ} {P : Planes n} {v : Face n → Vec3} {xd : Bool → Fin n → Vec3}

def right (P : Planes n) (v : Face n → Vec3) (xd : Bool → Fin n → Vec3) (i : Fin n) :=
  flow (P.normal (side i)) (v (side i)) (vertex P false i) (vertex P true i)
    (xd false i) (xd true i)
def left (P : Planes n) (v : Face n → Vec3) (xd : Bool → Fin n → Vec3) (i : Fin n) :=
  flow (P.normal (side i)) (v (side i)) (vertex P true (prev i)) (vertex P false (prev i))
    (xd true (prev i)) (xd false (prev i))
def top (P : Planes n) (v : Face n → Vec3) (xd : Bool → Fin n → Vec3) (i : Fin n) :=
  flow (P.normal (side i)) (v (side i)) (vertex P true i) (vertex P true (prev i))
    (xd true i) (xd true (prev i))
def bottom (P : Planes n) (v : Face n → Vec3) (xd : Bool → Fin n → Vec3) (i : Fin n) :=
  flow (P.normal (side i)) (v (side i)) (vertex P false (prev i)) (vertex P false i)
    (xd false (prev i)) (xd false i)

theorem vertical (hP : OpenPrism P) (hT : Tangent P) (he : VertexEqs P v xd) (i : Fin n) :
    right P v xd i + left P v xd (succ i) =
    -edgeTerm P v (side i) (side (succ i)) (vertex P false i) (vertex P true i) := by
  obtain ⟨_,a,b⟩ := vertex_dots P hT hP false i
  obtain ⟨_,c,d⟩ := vertex_dots P hT hP true i
  rw [right,left,prev_succ]
  exact flow_pair _ _ _ _ _ _ _ _ (hP.unit _) (hP.unit _) a c b d
    (cross_ne_of_det (det_ne_of_open hP true i)) (vertical_det_pos P hT hP i)
    (he false i).2.1 (he false i).2.2 (he true i).2.1 (he true i).2.2

theorem horizontal (hP : OpenPrism P) (hT : Tangent P) (he : VertexEqs P v xd)
    (hv : ∀ s, v (cap s) = 0) (i : Fin n) :
    top P v xd i + bottom P v xd i =
      -(∑ s : Bool, edgeTerm P v (cap s) (side i) (vertex P s (prev i)) (vertex P s i)) := by
  have hp (s : Bool) := vertex_dots P hT hP s (prev i)
  have hx (s : Bool) := he s (prev i)
  have hc (s : Bool) := cross_ne_13 (det_ne_of_open hP s (prev i))
  simp only [succ_prev] at hp hx hc
  have hm (s : Bool) := vertex_dots P hT hP s i
  have hu := flow_pair _ _ (v (cap true)) (v (side i)) _ _ _ _
    (hP.unit (cap true)) (hP.unit (side i))
    (hp true).1 (hm true).1 (hp true).2.2 (hm true).2.1 (hc true)
    (top_det_pos P hT hP i) (hx true).1 (hx true).2.2 (he true i).1 (he true i).2.1
  have hsign : 0 < det3 (P.normal (cap false)) (vertex P false i) (vertex P false (prev i)) := by
    have hs (N x y : Vec3) : det3 N x y = -det3 N y x := by vnorm
    rw [hs]
    exact neg_pos.mpr (bottom_det_neg P hT hP i)
  have hl := flow_pair _ _ (v (cap false)) (v (side i)) _ _ _ _
    (hP.unit (cap false)) (hP.unit (side i))
    (hm false).1 (hp false).1 (hm false).2.1 (hp false).2.2 (hc false)
    hsign (he false i).1 (he false i).2.1 (hx false).1 (hx false).2.2
  rw [swap_join] at hl
  rw [hv,flow_zero,zero_add] at hu hl
  rw [Fintype.sum_bool,neg_add,top,bottom,hu,hl]
  simp only [edgeTerm,join,hv]

end
end SteinitzPrism.Mesh.Motion
