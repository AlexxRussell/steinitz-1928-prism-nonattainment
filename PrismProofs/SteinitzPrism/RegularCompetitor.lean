module

public import PrismProofs.SteinitzPrism.MeshData
public import PrismProofs.SteinitzPrism.MeshBasic
public import PrismProofs.SteinitzPrism.PrismGeometry

@[expose] public section

/-! A unit-tangent regular prism in the signed mesh coordinates. -/
namespace SteinitzPrism.Mesh
noncomputable section
open Real Finset

variable {n : ℕ}

private def halfStep (n : ℕ) : ℝ := π / (n : ℝ)
private def angle (i : Fin n) : ℝ := (i.val : ℝ) * (2 * halfStep n)
private def radial (a : ℝ) : Vec3 := (cos a, sin a, 0)
private def pole (s : Bool) : Vec3 := (0, 0, Basic.spin s)
private def corner (s : Bool) (u a : ℝ) : Vec3 := (cos a / cos u, sin a / cos u, Basic.spin s)

private def regularPlanes (n : ℕ) : Planes n where
  normal := Sum.elim pole (fun i => radial (angle i))
  level := fun _ => 1

private theorem halfStep_bounds (hn : 7 ≤ n) :
    0 < halfStep n ∧ halfStep n < π / 2 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  exact ⟨div_pos pi_pos (by linarith), div_lt_div_of_pos_left pi_pos (by norm_num) hn'⟩

private theorem full_turn (hn : 7 ≤ n) : (n : ℝ) * (2 * halfStep n) = 2 * π := by
  have hn' : (0 : ℝ) < n := by positivity
  unfold halfStep
  field_simp

private theorem angle_succ {α : Type} (hn : 7 ≤ n) (i : Fin n)
    (f : ℝ → α) (hf : ∀ a, f (a + 2 * π) = f a) :
    f (angle (succ i)) = f (angle i + 2 * halfStep n) := by
  unfold angle
  rw [Basic.next_val]
  split
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  · have he : (i.val : ℝ) + 1 = n := by exact_mod_cast (show i.val + 1 = n by omega)
    rw [Nat.cast_zero, zero_mul]
    rw [show (i.val : ℝ) * (2 * halfStep n) + 2 * halfStep n = 0 + 2 * π by
      rw [← full_turn hn]
      conv_rhs => rw [← he]
      ring, hf]

private theorem cos_halfStep_pos (hn : 7 ≤ n) : 0 < cos (halfStep n) := by
  obtain ⟨h₁, h₂⟩ := halfStep_bounds hn
  exact cos_pos_of_mem_Ioo ⟨by linarith, h₂⟩

private theorem radial_succ (hn : 7 ≤ n) (i : Fin n) :
    radial (angle (succ i)) = radial (angle i + 2 * halfStep n) := by
  apply angle_succ hn i
  intro a
  simp only [radial, cos_add_two_pi, sin_add_two_pi]

private theorem spin_sq (s : Bool) : Basic.spin s * Basic.spin s = 1 := by
  cases s <;> norm_num [Basic.spin]

private theorem pole_det (s : Bool) (a b : ℝ) :
    det3 (pole s) (radial a) (radial b) = Basic.spin s * sin (b - a) := by
  simp only [pole, radial, det3, dot3, cross3, sin_sub]
  ring

private theorem oriented (hn : 7 ≤ n) (s : Bool) (i : Fin n) :
    0 < Basic.spin s * det3 (pole s) (radial (angle i)) (radial (angle (succ i))) := by
  rw [radial_succ hn, pole_det, add_sub_cancel_left, ← mul_assoc, spin_sq, one_mul]
  obtain ⟨h₁, h₂⟩ := halfStep_bounds hn
  exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private theorem radial_dot (s : Bool) (u a b : ℝ) :
    dot3 (radial b) (corner s u a) = cos (b - a) / cos u := by
  simp only [radial, corner, dot3, cos_sub]
  ring

/- Recover the explicit intersection from the three support equations. -/
private theorem meet_unit {a b c x : Vec3} (hd : det3 a b c ≠ 0)
    (ha : dot3 a x = 1) (hb : dot3 b x = 1) (hc : dot3 c x = 1) :
    meet a b c 1 1 1 = x := by
  have h : dot3 a x • cross3 b c + dot3 b x • cross3 c a + dot3 c x • cross3 a b =
      det3 a b c • x := by
    ext <;> simp [det3, dot3, cross3] <;> ring
  rw [ha, hb, hc] at h
  rw [meet, h, inv_smul_smul₀ hd]

private theorem regular_vertex (hn : 7 ≤ n) (s : Bool) (i : Fin n) :
    vertex (regularPlanes n) s i = corner s (halfStep n) (angle i + halfStep n) := by
  change meet (pole s) (radial (angle i)) (radial (angle (succ i))) 1 1 1 = _
  apply meet_unit
  · exact right_ne_zero_of_mul (oriented hn s i).ne'
  · simp only [dot3, pole, corner, zero_mul, zero_add, spin_sq]
  · rw [radial_dot, show angle i - (angle i + halfStep n) = -halfStep n by ring,
      cos_neg, div_self (cos_halfStep_pos hn).ne']
  · rw [radial_succ hn, radial_dot,
      show angle i + 2 * halfStep n - (angle i + halfStep n) = halfStep n by ring,
      div_self (cos_halfStep_pos hn).ne']

/- The two incident normals are at angular distances ±u from the corner.
   On the entire intervening open arc the cosine is strictly smaller. -/
private theorem cos_lt_on_arc {u t : ℝ} (hu : 0 < u) (hl : u < t) (hr : t < 2 * π - u) :
    cos t < cos u := by
  rcases le_total t π with h | h
  · exact cos_lt_cos_of_nonneg_of_le_pi hu.le h hl
  · rw [← cos_two_pi_sub t]
    exact cos_lt_cos_of_nonneg_of_le_pi hu.le (by linarith) (by linarith)

private theorem side_strict (hn : 7 ≤ n) (i j : Fin n) (h₀ : j ≠ i) (h₁ : j ≠ succ i) :
    cos (angle j - (angle i + halfStep n)) < cos (halfStep n) := by
  have hnxt : j.val ≠ (if i.val + 1 < n then i.val + 1 else 0) := by
    rw [← Basic.next_val]
    exact fun he => h₁ (Fin.ext he)
  -- Choose the representative of j strictly between i+1 and i+n.
  obtain ⟨k, hk, hk', he⟩ : ∃ k : ℕ, i.val + 1 < k ∧ k < i.val + n ∧
      cos (angle j - (angle i + halfStep n)) =
      cos ((k : ℝ) * (2 * halfStep n) - (angle i + halfStep n)) := by
    by_cases h : i.val < j.val
    · exact ⟨j.val, by split at hnxt <;> omega, by omega, rfl⟩
    · refine ⟨j.val + n, by split at hnxt <;> omega, by omega, ?_⟩
      rw [Nat.cast_add, add_mul, full_turn hn, add_sub_right_comm, cos_add_two_pi]
      rfl
  have hu := (halfStep_bounds hn).1
  have hstep : 0 < 2 * halfStep n := by positivity
  have hl : (i.val : ℝ) + 1 < k := by exact_mod_cast hk
  have hr : (k : ℝ) < i.val + (n : ℝ) := by exact_mod_cast hk'
  rw [he]
  apply cos_lt_on_arc hu
  · unfold angle
    linarith only [mul_lt_mul_of_pos_right hl hstep]
  · unfold angle
    linarith only [mul_lt_mul_of_pos_right hr hstep, full_turn hn]

private theorem regular_open (hn : 7 ≤ n) : OpenPrism (regularPlanes n) := by
  refine ⟨by omega, ?_, oriented hn, ?_⟩
  · rintro (s | i)
    · change dot3 (pole s) (pole s) = 1
      simp only [dot3, pole, zero_mul, zero_add, spin_sq]
    · change dot3 (radial (angle i)) (radial (angle i)) = 1
      simpa only [dot3, radial, zero_mul, add_zero, sq] using cos_sq_add_sin_sq (angle i)
  · rintro s i (t | j) hj
    · have ht : t ≠ s := fun h => hj (Or.inl (congrArg cap h))
      rw [regular_vertex hn]
      change dot3 (pole t) _ < 1
      cases s <;> cases t
      · exact (ht rfl).elim
      · norm_num [dot3, pole, corner, Basic.spin]
      · norm_num [dot3, pole, corner, Basic.spin]
      · exact (ht rfl).elim
    · have hi : j ≠ i := fun h => hj (Or.inr (Or.inl (congrArg side h)))
      have hs : j ≠ succ i := fun h => hj (Or.inr (Or.inr (congrArg side h)))
      rw [regular_vertex hn]
      change dot3 (radial (angle j)) _ < 1
      rw [radial_dot, div_lt_one (cos_halfStep_pos hn)]
      exact side_strict hn i j hi hs

/- For the two area formulas, express the endpoints of side i at the
   symmetric angles a-u and a+u, where a is the normal angle of i. -/
private theorem prev_vertex (hn : 7 ≤ n) (s : Bool) (i : Fin n) :
    vertex (regularPlanes n) s (prev i) = corner s (halfStep n) (angle i - halfStep n) := by
  have hp : ∀ a : ℝ, corner s (halfStep n) (a + 2 * π - halfStep n) =
      corner s (halfStep n) (a - halfStep n) := by
    intro a
    rw [add_sub_right_comm]
    simp only [corner, cos_add_two_pi, sin_add_two_pi]
  have h := angle_succ hn (prev i) (fun a => corner s (halfStep n) (a - halfStep n)) hp
  rw [Basic.next_prev, show angle (prev i) + 2 * halfStep n - halfStep n =
      angle (prev i) + halfStep n by ring] at h
  rw [regular_vertex hn, h]

private theorem cap_piece (s : Bool) (u a : ℝ) (hu : cos u ≠ 0) :
    volEdge (pole s) (corner s u (a - u)) (corner s u (a + u)) = Basic.spin s * tan u := by
  calc
    _ = Basic.spin s * sin (a + u - (a - u)) / (2 * cos u ^ 2) := by
      simp only [volEdge, det3, dot3, cross3, pole, corner, sin_sub]
      ring
    _ = _ := by
      rw [show a + u - (a - u) = 2 * u by ring, sin_two_mul, tan_eq_sin_div_cos]
      field_simp

private theorem side_piece (u a : ℝ) :
    volEdge (radial a) (corner true u (a + u) - corner false u (a - u))
      (corner true u (a - u) - corner false u (a + u)) = 4 * tan u := by
  calc
    _ = 2 * (sin (a + u - a) - sin (a - u - a)) / cos u := by
      rw [sin_sub (a + u) a, sin_sub (a - u) a]
      simp [volEdge, det3, dot3, cross3, radial, corner, Basic.spin]
      ring
    _ = _ := by
      rw [add_sub_cancel_left, show a - u - a = -u by ring, sin_neg, tan_eq_sin_div_cos]
      ring

private theorem cap_area (hn : 7 ≤ n) (s : Bool) :
    area (regularPlanes n) (cap s) = (n : ℝ) * tan (halfStep n) := by
  have edge (i : Fin n) : volEdge (pole s) (vertex (regularPlanes n) s i)
      (vertex (regularPlanes n) s (succ i)) = Basic.spin s * tan (halfStep n) := by
    have hv := prev_vertex hn s (succ i)
    rw [Basic.prev_next] at hv
    rw [hv, regular_vertex hn]
    exact cap_piece s _ _ (cos_halfStep_pos hn).ne'
  change Basic.spin s * ∑ i, volEdge (pole s) (vertex (regularPlanes n) s i)
    (vertex (regularPlanes n) s (succ i)) = _
  simp only [edge, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_left_comm, ← mul_assoc (Basic.spin s), spin_sq, one_mul]

private theorem side_area (hn : 7 ≤ n) (i : Fin n) :
    area (regularPlanes n) (side i) = 4 * tan (halfStep n) := by
  change volEdge (radial (angle i))
    (vertex (regularPlanes n) true i - vertex (regularPlanes n) false (prev i))
    (vertex (regularPlanes n) true (prev i) - vertex (regularPlanes n) false i) = _
  rw [prev_vertex hn, prev_vertex hn, regular_vertex hn, regular_vertex hn, side_piece]

private theorem regular_surface (hn : 7 ≤ n) :
    surface (regularPlanes n) = 6 * (n : ℝ) * tan (halfStep n) := by
  unfold surface
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  change area (regularPlanes n) (cap true) + area (regularPlanes n) (cap false) +
    ∑ i, area (regularPlanes n) (side i) = _
  simp only [cap_area hn, side_area hn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem regular_volume (hn : 7 ≤ n) :
    volume (regularPlanes n) = 2 * (n : ℝ) * tan (halfStep n) := by
  have h : ∀ j, (regularPlanes n).level j = 1 := fun _ => rfl
  unfold volume
  simp only [h, one_mul]
  change surface (regularPlanes n) / 3 = _
  rw [regular_surface hn]
  ring

private theorem regular_quotient (hn : 7 ≤ n) :
    quotient (regularPlanes n) = 27 * (2 * (n : ℝ) * tan (halfStep n)) := by
  obtain ⟨h₁, h₂⟩ := halfStep_bounds hn
  have ht := tan_pos_of_pos_of_lt_pi_div_two h₁ h₂
  have hn' : (0 : ℝ) < n := by positivity
  unfold quotient
  rw [regular_surface hn, regular_volume hn]
  field_simp
  ring

/-- The unit-tangent regular right prism supplies the competitor for every n ≥ 7. -/
theorem regular_competitor {n : ℕ} (hn : 7 ≤ n) :
    ∃ Q : Planes n, OpenPrism Q ∧ quotient Q ≤ 27 * (4 * Real.sqrt 3) := by
  refine ⟨regularPlanes n, regular_open hn, ?_⟩
  rw [regular_quotient hn]
  exact mul_le_mul_of_nonneg_left (regular_prism_volume_lt_four_sqrt3 hn).le (by norm_num)

end
end SteinitzPrism.Mesh
