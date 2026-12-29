module

public import PrismProofs.SteinitzPrism.MeshData

@[expose] public section

/-! The rational Q20 comparator in raw mesh coordinates, including the signs
of the two cap fans and the diagonal formula for every side. -/

namespace SteinitzPrism.Mesh
noncomputable section

/-- The first cap in the table has positive cyclic orientation. -/
private def faceIndex : Face 6 → Fin 8
  | .inl s => if s then 0 else 1
  | .inr i => ⟨2 + i.val, by omega⟩

private def cornerIndex (s : Bool) (i : Fin 6) : Fin 12 :=
  ⟨(if s then 0 else 6) + i.val, by split <;> omega⟩

def q20Planes : Planes 6 where
  normal j := q20Normal (faceIndex j)
  level _ := 1

private theorem incidence_table (s : Bool) (i : Fin 6) (j : Face 6) :
    q20Incident (cornerIndex s i) (faceIndex j) = true ↔ incident s i j := by
  unfold incident
  cases j with
  | inl t => revert s i t; decide
  | inr k => revert s i k; decide

private theorem on_plane (s : Bool) (i : Fin 6) (j : Face 6) (h : incident s i j) :
    dot3 (q20Planes.normal j) (q20Vert (cornerIndex s i)) = 1 :=
  q20_halfspace_eq _ _ ((incidence_table s i j).mpr h)

/- The integer determinant of the three numerator rows determines the sign
since all denominators are positive. -/
private theorem normal_den_pos (i : Fin 8) : 0 < ((q20NormalInt i).2.2.2 : ℝ) := by
  have hi : ∀ f : Fin 8, 0 < (q20NormalInt f).2.2.2 := by decide
  exact_mod_cast hi i

private theorem normal_det (a b c : Fin 8) :
    det3 (q20Normal a) (q20Normal b) (q20Normal c) =
      (detInt (q20NormalInt a) (q20NormalInt b) (q20NormalInt c) : ℝ) /
      (((q20NormalInt a).2.2.2 : ℝ) * ((q20NormalInt b).2.2.2 : ℝ) *
        ((q20NormalInt c).2.2.2 : ℝ)) := by
  unfold det3 dot3 cross3 q20Normal detInt
  push_cast
  field_simp [(normal_den_pos a).ne', (normal_den_pos b).ne', (normal_den_pos c).ne']

private theorem q20_orient (s : Bool) (i : Fin 6) :
    0 < (if s then (1 : ℝ) else -1) *
      det3 (q20Planes.normal (cap s)) (q20Planes.normal (side i))
        (q20Planes.normal (side (succ i))) := by
  have signs : ∀ t : Bool, ∀ k : Fin 6,
      0 < (if t then (1 : ℤ) else -1) *
        detInt (q20NormalInt (faceIndex (cap t))) (q20NormalInt (faceIndex (side k)))
          (q20NormalInt (faceIndex (side (succ k)))) := by decide
  simp only [q20Planes, normal_det, ← mul_div_assoc]
  refine div_pos ?_ (mul_pos (mul_pos (normal_den_pos _) (normal_den_pos _)) (normal_den_pos _))
  exact_mod_cast signs s i

/-- The adjugate identity also recovers a point from its three supports. -/
private theorem recover (a b c x : Vec3) (h : det3 a b c ≠ 0) :
    meet a b c (dot3 a x) (dot3 b x) (dot3 c x) = x := by
  have adj : dot3 a x • cross3 b c + dot3 b x • cross3 c a + dot3 c x • cross3 a b =
      det3 a b c • x := by
    ext <;> simp only [det3, dot3, cross3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul] <;> ring
  rw [meet, adj, inv_smul_smul₀ h]

private theorem q20_vertex (s : Bool) (i : Fin 6) :
    vertex q20Planes s i = q20Vert (cornerIndex s i) := by
  have hn := (mul_ne_zero_iff.mp (q20_orient s i).ne').2
  have h := recover _ _ _ (q20Vert (cornerIndex s i)) hn
  rw [on_plane s i (cap s) (Or.inl rfl), on_plane s i (side i) (Or.inr (Or.inl rfl)),
    on_plane s i (side (succ i)) (Or.inr (Or.inr rfl))] at h
  exact h

theorem q20_open : OpenPrism q20Planes where
  hn := by decide
  unit j := q20Normal_unit (faceIndex j)
  orient := q20_orient
  strict s i j h := by
    rw [q20_vertex]
    apply q20_halfspace_lt (cornerIndex s i) (faceIndex j)
    exact Bool.eq_false_iff.mpr (mt (incidence_table s i j).mp h)

/- On a unit support plane each tetrahedral determinant is the sum of
three oriented edge determinants. The internal diagonals then cancel. -/
private theorem triangle_det {N a b c : Vec3} (hu : dot3 N N = 1)
    (ha : dot3 N a = 1) (hb : dot3 N b = 1) (hc : dot3 N c = 1) :
    det3 a b c = det3 N b c - det3 N a c + det3 N a b := by
  have h : dot3 N N * det3 a b c =
      dot3 N a * det3 N b c - dot3 N b * det3 N a c + dot3 N c * det3 N a b := by
    unfold det3 dot3 cross3
    ring
  simpa only [hu, ha, hb, hc, one_mul] using h

private theorem edge_reverse (N a b : Vec3) : volEdge N a b = -volEdge N b a := by
  unfold volEdge det3 dot3 cross3
  ring

private theorem hex_fan {N a b c d e f : Vec3} (hu : dot3 N N = 1)
    (ha : dot3 N a = 1) (hb : dot3 N b = 1) (hc : dot3 N c = 1)
    (hd : dot3 N d = 1) (he : dot3 N e = 1) (hf : dot3 N f = 1) :
    volEdge N a b + volEdge N b c + volEdge N c d +
        volEdge N d e + volEdge N e f + volEdge N f a =
      (det3 a b c + det3 a c d + det3 a d e + det3 a e f) / 2 := by
  rw [triangle_det hu ha hb hc, triangle_det hu ha hc hd,
    triangle_det hu ha hd he, triangle_det hu ha he hf, edge_reverse N f a]
  unfold volEdge
  ring

private theorem hex_reverse (N a b c d e f : Vec3) :
    -1 * (volEdge N a b + volEdge N b c + volEdge N c d +
        volEdge N d e + volEdge N e f + volEdge N f a) =
      volEdge N f e + volEdge N e d + volEdge N d c +
        volEdge N c b + volEdge N b a + volEdge N a f := by
  rw [edge_reverse N a b, edge_reverse N b c, edge_reverse N c d,
    edge_reverse N d e, edge_reverse N e f, edge_reverse N f a]
  ring

/-- Here the cyclic order starts at the upper previous corner and goes
down to the lower previous corner, as in the final twelve Q20 triangles. -/
private theorem quad_fan {N a b c d : Vec3} (hu : dot3 N N = 1)
    (ha : dot3 N a = 1) (hb : dot3 N b = 1) (hc : dot3 N c = 1) (hd : dot3 N d = 1) :
    volEdge N (d - b) (a - c) = (det3 a b c + det3 a c d) / 2 := by
  rw [triangle_det hu ha hb hc, triangle_det hu ha hc hd]
  simp only [volEdge, det3, dot3, cross3, Prod.fst_sub, Prod.snd_sub]
  ring

private def triD (t : Fin 20) : ℝ :=
  det3 (q20Vert (q20Tri t).1) (q20Vert (q20Tri t).2.1) (q20Vert (q20Tri t).2.2.1)

private theorem on_cap (s : Bool) (i : Fin 6) :
    dot3 (q20Planes.normal (cap s)) (q20Vert (cornerIndex s i)) = 1 :=
  on_plane s i (cap s) (Or.inl rfl)

private theorem upper_area :
    area q20Planes (cap true) = (triD 0 + triD 1 + triD 2 + triD 3) / 2 := by
  simp only [cap, area, Fin.sum_univ_six, q20_vertex, ↓reduceIte, one_mul]
  exact hex_fan (q20_open.unit (cap true)) (on_cap true 0) (on_cap true 1) (on_cap true 2)
    (on_cap true 3) (on_cap true 4) (on_cap true 5)

private theorem lower_area :
    area q20Planes (cap false) = (triD 4 + triD 5 + triD 6 + triD 7) / 2 := by
  simp only [cap, area, Fin.sum_univ_six, q20_vertex, Bool.false_eq_true, ↓reduceIte]
  let v (i : Fin 6) := q20Vert (cornerIndex false i)
  exact (hex_reverse (q20Planes.normal (cap false)) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)).trans
    (hex_fan (q20_open.unit (cap false)) (on_cap false 5) (on_cap false 4) (on_cap false 3)
      (on_cap false 2) (on_cap false 1) (on_cap false 0))

private theorem side_area (i : Fin 6) :
    area q20Planes (side i) =
      (triD ⟨8 + 2*i.val, by omega⟩ + triD ⟨9 + 2*i.val, by omega⟩) / 2 := by
  have curr (s : Bool) := on_plane s i (side i) (Or.inr (Or.inl rfl))
  have before (s : Bool) := on_plane s (prev i) (side i) (Or.inr (Or.inr (by
    have h : ∀ j : Fin 6, succ (prev j) = j := by decide
    rw [h])))
  simp only [side, area, q20_vertex]
  rw [quad_fan (q20_open.unit (side i)) (before true) (before false) (curr false) (curr true)]
  fin_cases i <;> rfl

/- The table has four triangles per cap and two per side, in face order. -/
private theorem group_twenty (f : Fin 20 → ℝ) :
    (∑ i, f i) =
      (f 0 + f 1 + f 2 + f 3) + (f 4 + f 5 + f 6 + f 7) +
        ((f 8 + f 9) + (f 10 + f 11) + (f 12 + f 13) +
         (f 14 + f 15) + (f 16 + f 17) + (f 18 + f 19)) := by
  simp only [Fin.sum_univ_castSucc, Finset.univ_eq_empty, Finset.sum_empty, zero_add, ← add_assoc]
  rfl

theorem q20_surface : surface q20Planes = 3 * q20Volume := by
  have h : surface q20Planes = (∑ t, triD t) / 2 := by
    rw [surface, Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_six, group_twenty]
    simp only [upper_area, lower_area, side_area, ← add_div]
    rfl
  rw [h]
  change (∑ t, triD t) / 2 = 3 * ((∑ t, triD t) / 6)
  ring

theorem q20_volume : volume q20Planes = q20Volume := by
  have hl : Tangent q20Planes := fun _ => rfl
  unfold Tangent at hl
  unfold volume
  simp only [hl, one_mul]
  change surface q20Planes / 3 = q20Volume
  rw [q20_surface]
  ring

theorem q20_quotient : quotient q20Planes = 27 * q20Volume := by
  have hv : 0 < q20Volume := by
    change 0 < (∑ t, triD t) / 6
    exact div_pos (Finset.sum_pos (fun i _ => (q20_tri_bounds i).1) Finset.univ_nonempty)
      (by norm_num)
  rw [quotient, q20_surface, q20_volume]
  field_simp
  ring

/-- The six-sided open competitor for the raw mesh quotient. -/
theorem six_competitor : ∃ Q : Planes 6, OpenPrism Q ∧ quotient Q ≤ 27 * q20Volume :=
  ⟨q20Planes, q20_open, q20_quotient.le⟩

end
end SteinitzPrism.Mesh
