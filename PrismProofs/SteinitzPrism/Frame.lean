module

public import PrismProofs.SteinitzPrism.MeshData

@[expose] public section

/-!
# Direct coordinates for a pair of cap normals

The third row points along the difference of the cap normals. The first
row points along their sum, with a perpendicular choice for antipodes.
Choosing the second row as the cross product of the third and first
preserves the signs in the corner, edge and polygon formulas.
-/

namespace SteinitzPrism.Mesh
noncomputable section

/-- The two independent rows of a positively oriented orthonormal frame. -/
structure DirectFrame where
  x : Vec3
  z : Vec3
  xx : dot3 x x = 1
  zz : dot3 z z = 1
  xz : dot3 x z = 0

namespace DirectFrame

private theorem dot_symm (a b : Vec3) : dot3 a b = dot3 b a := by
  unfold dot3
  ring

private theorem dot_add (a b c : Vec3) :
    dot3 a (b + c) = dot3 a b + dot3 a c := by
  simp only [dot3, Prod.fst_add, Prod.snd_add]
  ring

private theorem dot_scale (a b : Vec3) (r : ℝ) :
    dot3 a (r • b) = r * dot3 a b := by
  simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem cross_dot (a b u v : Vec3) :
    dot3 (cross3 a b) (cross3 u v) = dot3 a u * dot3 b v - dot3 b u * dot3 a v := by
  unfold dot3 cross3
  ring

private theorem triple_cross (a b c : Vec3) :
    cross3 a (cross3 b c) = dot3 a c • b - dot3 a b • c := by
  ext <;> simp only [dot3, cross3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> ring

variable (F : DirectFrame)

def y : Vec3 := cross3 F.z F.x

theorem xy : cross3 F.x F.y = F.z := by
  rw [y, triple_cross, F.xx, F.xz, one_smul, zero_smul, sub_zero]

theorem yz : cross3 F.y F.z = F.x := by
  have skew (a b : Vec3) : cross3 a b = -cross3 b a := by
    ext <;> simp only [cross3, Prod.fst_neg, Prod.snd_neg] <;> ring
  rw [skew, y, triple_cross, dot_symm F.z F.x, F.xz, F.zz, zero_smul,
    one_smul, zero_sub, neg_neg]

theorem yy : dot3 F.y F.y = 1 := by
  rw [y, cross_dot, F.zz, F.xx, F.xz, zero_mul, sub_zero, one_mul]

theorem x_dot_y : dot3 F.x F.y = 0 := by
  unfold y dot3 cross3
  ring

theorem z_dot_y : dot3 F.z F.y = 0 := by
  unfold y dot3 cross3
  ring

/-- The determinant of the actual rows, in coordinate order. -/
theorem det_eq_one : det3 F.x F.y F.z = 1 := by
  rw [det3, F.yz, F.xx]

/-- Cofactor expansion of the identity, before using orthonormality. -/
private theorem cofactor (a b c u : Vec3) :
    dot3 a u • cross3 b c + dot3 b u • cross3 c a + dot3 c u • cross3 a b =
      det3 a b c • u := by
  ext <;> simp only [det3, dot3, cross3, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem resolve (u : Vec3) :
    dot3 F.x u • F.x + dot3 F.y u • F.y + dot3 F.z u • F.z = u := by
  have h := cofactor F.x F.y F.z u
  rw [F.yz, F.xy, F.det_eq_one, one_smul] at h
  exact h

/-- Taking components and expanding them back in the three ordered rows. -/
def coords : Vec3 ≃ₗ[ℝ] Vec3 where
  toFun u := (dot3 F.x u, dot3 F.y u, dot3 F.z u)
  invFun v := v.1 • F.x + v.2.1 • F.y + v.2.2 • F.z
  map_add' u v := by
    ext <;> simp only [dot_add, Prod.fst_add, Prod.snd_add]
  map_smul' r v := by
    ext <;> simp only [dot_scale, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      RingHom.id_apply]
  left_inv := F.resolve
  right_inv v := by
    simp only [dot_add, dot_scale, F.xx, F.yy, F.zz, F.x_dot_y, F.xz, F.z_dot_y,
      dot_symm F.y F.x, dot_symm F.z F.x, dot_symm F.y F.z, mul_one, mul_zero,
      add_zero, zero_add]

theorem coords_apply (a : Vec3) :
    F.coords a = (dot3 F.x a, dot3 F.y a, dot3 F.z a) := rfl

theorem coords_dot (u v : Vec3) :
    dot3 (F.coords u) (F.coords v) = dot3 u v := by
  have h := congrArg (dot3 v) (F.resolve u)
  simp only [dot_add, dot_scale, dot_symm v F.x, dot_symm v F.y, dot_symm v F.z,
    dot_symm v u] at h
  exact h

theorem coords_cross (u v : Vec3) :
    cross3 (F.coords u) (F.coords v) = F.coords (cross3 u v) := by
  have h₁ := cross_dot F.y F.z u v
  have h₃ := cross_dot F.x F.y u v
  rw [F.yz] at h₁
  rw [F.xy] at h₃
  exact Prod.ext h₁.symm (Prod.ext (cross_dot F.z F.x u v).symm h₃.symm)

theorem coords_det (u v w : Vec3) :
    det3 (F.coords u) (F.coords v) (F.coords w) = det3 u v w := by
  rw [det3, coords_cross, coords_dot, det3]

/-! ## The cap axes -/

private theorem normalize {w : Vec3} (hw : w ≠ 0) :
    ∃ (r : ℝ) (e : Vec3), 0 < r ∧ dot3 e e = 1 ∧ w = r • e := by
  have hp : 0 < dot3 w w := by
    by_contra! h
    apply hw
    unfold dot3 at h
    have h₁ := mul_self_nonneg w.1
    have h₂ := mul_self_nonneg w.2.1
    have h₃ := mul_self_nonneg w.2.2
    ext <;> apply mul_self_eq_zero.mp <;> linarith
  let r := Real.sqrt (dot3 w w)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : dot3 w w = r ^ 2 := (Real.sq_sqrt hp.le).symm
  refine ⟨r, r⁻¹ • w, hr, ?_, (smul_inv_smul₀ hr.ne' w).symm⟩
  rw [dot_scale, dot_symm, dot_scale, hr2]
  field_simp

/-- The antipodal case needs a free choice of horizontal axis. -/
private theorem perpendicular (z : Vec3) : ∃ x : Vec3, dot3 x x = 1 ∧ dot3 x z = 0 := by
  by_cases hz : z.1 = 0
  · exact ⟨(1, 0, 0), by simp [dot3], by simp [dot3, hz]⟩
  let w : Vec3 := (-z.2.1, z.1, 0)
  have hw : w ≠ 0 := fun h => hz (congrArg (fun a : Vec3 => a.2.1) h)
  have hwz : dot3 z w = 0 := by unfold w dot3; ring
  obtain ⟨r, x, hr, hx, he⟩ := normalize hw
  rw [he, dot_scale] at hwz
  exact ⟨x, hx, (dot_symm x z).trans ((mul_eq_zero.mp hwz).resolve_left hr.ne')⟩

private theorem first_axis (w z : Vec3) (hwz : dot3 z w = 0) :
    ∃ (r : ℝ) (x : Vec3), 0 ≤ r ∧ dot3 x x = 1 ∧ dot3 x z = 0 ∧ w = r • x := by
  by_cases hw : w = 0
  · obtain ⟨x, hx, hxz⟩ := perpendicular z
    exact ⟨0, x, le_rfl, hx, hxz, hw.trans (zero_smul ℝ x).symm⟩
  obtain ⟨r, x, hr, hx, he⟩ := normalize hw
  rw [he, dot_scale] at hwz
  exact ⟨r, x, hr.le, hx, (dot_symm x z).trans ((mul_eq_zero.mp hwz).resolve_left hr.ne'), he⟩

private theorem split_pair {a b : Vec3} {s t : ℝ}
    (hs : a + b = (s, 0, 0)) (ht : a - b = (0, 0, t)) :
    a = (s / 2, 0, t / 2) ∧ b = (s / 2, 0, -(t / 2)) := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hs ht
  rcases hs with ⟨hs₁, hs₂, hs₃⟩
  rcases ht with ⟨ht₁, ht₂, ht₃⟩
  constructor <;> ext <;> linarith

/-- Distinct unit vectors have symmetric coordinates in a direct frame.
The difference is always nonzero, while the sum may vanish. -/
theorem for_pair {u v : Vec3} (hu : dot3 u u = 1) (hv : dot3 v v = 1) (hne : u ≠ v) :
    ∃ (R : DirectFrame) (b c : ℝ), 0 ≤ b ∧ 0 < c ∧
      R.coords u = (b, 0, c) ∧ R.coords v = (b, 0, -c) := by
  obtain ⟨t, z, ht, hzz, hd⟩ := normalize (sub_ne_zero.mpr hne)
  have horth : dot3 (u - v) (u + v) = 0 := by
    calc
      _ = dot3 u u - dot3 v v := by
        simp only [dot3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
        ring
      _ = 0 := by rw [hu, hv, sub_self]
  rw [hd, dot_symm, dot_scale, dot_symm (u + v) z] at horth
  obtain ⟨s, x, hs, hxx, hxz, ha⟩ :=
    first_axis (u + v) z ((mul_eq_zero.mp horth).resolve_left ht.ne')
  let R : DirectFrame := ⟨x, z, hxx, hzz, hxz⟩
  refine ⟨R, s / 2, t / 2, div_nonneg hs zero_le_two, half_pos ht, split_pair ?_ ?_⟩
  · rw [← map_add, ha]
    change R.coords (s • R.x) = _
    simp only [coords_apply, dot_scale, R.xx, dot_symm R.y R.x, R.x_dot_y,
      dot_symm R.z R.x, R.xz, mul_one, mul_zero]
  · rw [← map_sub, hd]
    change R.coords (t • R.z) = _
    simp only [coords_apply, dot_scale, R.zz, R.xz, dot_symm R.y R.z, R.z_dot_y,
      mul_one, mul_zero]

/-! ## Signed mesh formulas -/

variable {n : ℕ}

/-- Only normals change coordinates. Supports and face labels stay fixed. -/
def rotate (P : Planes n) : Planes n :=
  ⟨fun j => F.coords (P.normal j), P.level⟩

theorem rotate_normal (P : Planes n) (j : Face n) :
    (F.rotate P).normal j = F.coords (P.normal j) := rfl

theorem rotate_level (P : Planes n) (j : Face n) :
    (F.rotate P).level j = P.level j := rfl

theorem coords_meet (a b c : Vec3) (r s t : ℝ) :
    meet (F.coords a) (F.coords b) (F.coords c) r s t = F.coords (meet a b c r s t) := by
  simp only [meet, coords_det, coords_cross, map_smul, map_add]

theorem rotate_vertex (P : Planes n) (s : Bool) (i : Fin n) :
    vertex (F.rotate P) s i = F.coords (vertex P s i) := by
  simp only [vertex, rotate_normal, rotate_level, coords_meet]

theorem coords_volEdge (a b c : Vec3) :
    volEdge (F.coords a) (F.coords b) (F.coords c) = volEdge a b c := by
  rw [volEdge, coords_det, volEdge]

theorem rotate_area (P : Planes n) (j : Face n) : area (F.rotate P) j = area P j := by
  cases j <;> simp only [area, rotate_normal, rotate_vertex, ← map_sub F.coords, coords_volEdge]

theorem rotate_surface (P : Planes n) : surface (F.rotate P) = surface P := by
  simp only [surface, rotate_area]

theorem rotate_volume (P : Planes n) : volume (F.rotate P) = volume P := by
  simp only [volume, rotate_area, rotate_level]

theorem rotate_quotient (P : Planes n) : quotient (F.rotate P) = quotient P := by
  rw [quotient, rotate_surface, rotate_volume, quotient]

theorem rotate_slack (P : Planes n) (s : Bool) (i : Fin n) (j : Face n) :
    (F.rotate P).level j - dot3 ((F.rotate P).normal j) (vertex (F.rotate P) s i) =
      P.level j - dot3 (P.normal j) (vertex P s i) := by
  rw [rotate_level, rotate_normal, rotate_vertex, coords_dot]

theorem rotate_strict_iff (P : Planes n) (s : Bool) (i : Fin n) (j : Face n) :
    dot3 ((F.rotate P).normal j) (vertex (F.rotate P) s i) < (F.rotate P).level j ↔
      dot3 (P.normal j) (vertex P s i) < P.level j := by
  rw [← sub_pos, rotate_slack, sub_pos]

theorem rotate_open_iff (P : Planes n) : OpenPrism (F.rotate P) ↔ OpenPrism P := by
  constructor
  · intro h
    refine ⟨h.hn, ?_, ?_, fun s i j hj => (F.rotate_strict_iff P s i j).mp (h.strict s i j hj)⟩
    · intro j
      simpa only [rotate_normal, coords_dot] using h.unit j
    · intro s i
      simpa only [rotate_normal, coords_det] using h.orient s i
  · intro h
    refine ⟨h.hn, ?_, ?_, fun s i j hj => (F.rotate_strict_iff P s i j).mpr (h.strict s i j hj)⟩
    · intro j
      rw [rotate_normal, coords_dot, h.unit]
    · intro s i
      simp only [rotate_normal, coords_det]
      exact h.orient s i

theorem rotate_minimum_iff (P : Planes n) : Minimum (F.rotate P) ↔ Minimum P := by
  simp only [Minimum, rotate_open_iff, rotate_quotient]

theorem rotate_tangent_iff (P : Planes n) : Tangent (F.rotate P) ↔ Tangent P := Iff.rfl

/-! ## First moments and the quadratic variation -/

theorem coords_triMom (N o a b : Vec3) :
    triMom (F.coords N) (F.coords o) (F.coords a) (F.coords b) = F.coords (triMom N o a b) := by
  simp only [triMom, ← map_sub F.coords, coords_volEdge, map_smul, map_add]

theorem rotate_moment (P : Planes n) (j : Face n) :
    moment (F.rotate P) j = F.coords (moment P j) := by
  cases j
  · simp only [moment, rotate_normal, rotate_level, rotate_vertex, ← map_smul F.coords,
      coords_triMom, ← map_sum F.coords]
  · simp only [moment, rotate_normal, rotate_vertex, coords_triMom, map_add]

theorem rotate_centered_iff (P : Planes n) : Centered (F.rotate P) ↔ Centered P := by
  simp only [Centered, rotate_moment, rotate_area, rotate_normal, ← map_smul F.coords,
    F.coords.injective.eq_iff]

theorem coords_edgeMean (a b v w : Vec3) :
    edgeMean (F.coords a) (F.coords b) (F.coords v) (F.coords w) = edgeMean a b v w := by
  simp only [edgeMean, coords_dot]

theorem rotate_edgeTerm (P : Planes n) (v : Face n → Vec3) (i j : Face n) (a b : Vec3) :
    edgeTerm (F.rotate P) (fun k => F.coords (v k)) i j (F.coords a) (F.coords b) =
      edgeTerm P v i j a b := by
  simp only [edgeTerm, rotate_normal, ← map_sub F.coords, coords_dot, coords_edgeMean]

theorem rotate_variation (P : Planes n) (v : Face n → Vec3) :
    variation (F.rotate P) (fun k => F.coords (v k)) = variation P v := by
  simp only [variation, rotate_area, coords_dot, rotate_vertex, rotate_edgeTerm]

theorem rotate_stable_iff (P : Planes n) : Stable (F.rotate P) ↔ Stable P := by
  constructor
  · intro h v hv hs
    rw [← F.rotate_variation P v]
    apply h
    · intro j
      rw [rotate_normal, coords_dot]
      exact hv j
    · intro s
      rw [hs, map_zero]
  · intro h v hv hs
    let w : Face n → Vec3 := fun k => F.coords.symm (v k)
    have hw : (fun k => F.coords (w k)) = v := funext fun k => F.coords.apply_symm_apply (v k)
    rw [← hw, rotate_variation]
    apply h
    · intro j
      rw [← F.coords_dot]
      simpa only [w, LinearEquiv.apply_symm_apply, rotate_normal] using hv j
    · intro s
      simp only [w, hs s, map_zero]

end DirectFrame

variable {n : ℕ}

/-- Opposite signs at any one pair of consecutive sides distinguish the caps. -/
theorem OpenPrism.cap_normals_ne {P : Planes n} (h : OpenPrism P) :
    P.normal (cap true) ≠ P.normal (cap false) := by
  intro he
  let i : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) h.hn⟩
  have hu := h.orient true i
  have hv := h.orient false i
  rw [he] at hu
  simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, neg_mul] at hu hv
  linarith only [hu, hv]

/-- The frame input of the finite mesh argument, for every number of sides. -/
theorem frame : ∀ P : Planes n, Minimum P → Tangent P →
    ∃ Q : Planes n, Minimum Q ∧ Tangent Q ∧ Framed Q := by
  intro P hP ht
  obtain ⟨R, b, c, hb, hc, hu, hv⟩ :=
    DirectFrame.for_pair (hP.1.unit (cap true)) (hP.1.unit (cap false)) hP.1.cap_normals_ne
  exact ⟨R.rotate P, (R.rotate_minimum_iff P).mpr hP, (R.rotate_tangent_iff P).mpr ht,
    b, c, hb, hc, hu, hv⟩

end
end SteinitzPrism.Mesh
