module

public import PrismProofs.SteinitzPrism.QuadEdges
public import PrismProofs.SteinitzPrism.CapWidth
public import PrismProofs.SteinitzPrism.MeshFlux

@[expose] public section

/-! Boundary incidences, including the equality of the two contact
triangles belonging to a shared edge. -/
namespace SteinitzPrism.Mesh.Side
open Basic Cap Finset
noncomputable section
variable {n : ℕ} {P : Planes n}

theorem balance (hc : Centered P) (i : Fin n) : (shape P i).Balance := hc (side i)

theorem distinct {N M x : Vec3} (h : dot3 N x = 1) (hl : dot3 M x < 1) : M ≠ N := by
  rintro rfl
  exact hl.ne h

theorem adj_upper (h : OpenPrism P) (ht : Tangent P) (i : Fin n) :
    Adjacent (shape P i).N (shape P i).c (shape P i).d (P.normal (cap true)) := by
  have he := opposite h false i
  rw [ht] at he
  exact ⟨h.unit _,(on_three h true i).1.trans (ht _),(on_three h true (prev i)).1.trans (ht _),
    distinct (good h ht i).pb he⟩

theorem adj_lower (h : OpenPrism P) (ht : Tangent P) (i : Fin n) :
    Adjacent (shape P i).N (shape P i).a (shape P i).b (P.normal (cap false)) := by
  have he := opposite h true i
  rw [ht] at he
  exact ⟨h.unit _,(on_three h false (prev i)).1.trans (ht _),(on_three h false i).1.trans (ht _),
    distinct (good h ht i).pc he⟩

theorem adj_right (h : OpenPrism P) (ht : Tangent P) (i : Fin n) :
    Adjacent (shape P i).N (shape P i).b (shape P i).c (P.normal (side (succ i))) := by
  have he := backward h false i
  rw [ht] at he
  exact ⟨h.unit _,(on_three h false i).2.2.trans (ht _),(on_three h true i).2.2.trans (ht _),
    distinct (good h ht i).pa he⟩

theorem adj_left (h : OpenPrism P) (ht : Tangent P) (i : Fin n) :
    Adjacent (shape P i).N (shape P i).d (shape P i).a (P.normal (side (prev i))) := by
  have he := before h false i
  rw [ht] at he
  exact ⟨h.unit _,(on_three h true (prev i)).2.1.trans (ht _),
    (on_three h false (prev i)).2.1.trans (ht _),distinct (good h ht i).pb he⟩

theorem edge_area (P : Planes n) (s : Bool) (i : Fin n) :
    Fan.edge (axis P s) (corners P s) (prev i) =
    spin s * det3 (P.normal (cap s)) (vertex P s (prev i)) (vertex P s i) / 2 := by
  rw [Fan.edge,corners,corners,next_prev,axis,spin_edge,Fan.move_origin]
  simp only [volEdge,(Quad.repeated _ _).1]
  ring

theorem upper_area (h : OpenPrism P) (ht : Tangent P) (hc : Centered P) (i : Fin n) :
    Fan.edge (axis P true) (corners P true) (prev i) =
      (shape P i).F * ap (shape P i).p (shape P i).q / 4 := by
  have he := (Quad.upper_edge (good h ht i) (balance hc i)).reverse_area (adj_upper h ht i)
  rw [edge_area,Quad.area_diagonal]
  change (1 : ℝ) * det3 (P.normal (cap true)) (shape P i).d (shape P i).c / 2 = _
  rw [he]
  ring

theorem lower_area (h : OpenPrism P) (ht : Tangent P) (hc : Centered P) (i : Fin n) :
    Fan.edge (axis P false) (corners P false) (prev i) =
      (shape P i).F * am (shape P i).p (shape P i).q / 4 := by
  have he := (Quad.lower_edge (good h ht i) (balance hc i)).reverse_area (adj_lower h ht i)
  rw [edge_area,Quad.area_diagonal]
  change (-1 : ℝ) * det3 (P.normal (cap false)) (shape P i).a (shape P i).b / 2 = _
  have ha (M a b : Vec3) : det3 M a b = -det3 M b a := by
    unfold det3 dot3 cross3
    ring
  rw [ha,he]
  ring

theorem triangle_sum (P : Planes n) (s : Bool) (r : Fin n) :
    area P (cap s) = ∑ i, Fan.edge (axis P s) (corners P s) (prev i) := by
  rw [Flux.sum_prev r (Fan.edge _ _),area_eq P s r]

theorem volume_positive (h : OpenPrism P) (ht : Tangent P) : 0 < volume P := by
  have hs : 0 ≤ ∑ i, area P (side i) :=
    sum_nonneg (fun i _ => (Quad.area_pos (good h ht i)).le)
  linarith only [hs,area_positive h true,area_positive h false,Flux.surface_sum ht]

end
end SteinitzPrism.Mesh.Side
