module

public import PrismProofs.SteinitzPrism.MeshData

@[expose] public section

/-! Pure algebra for the raw first variation: cyclic reindexing, Cramer vertices,
the edge cross identity for unit-tangent planes, edge fluxes, planarity and the
oriented-triangle (Green) identity for the side quadrilaterals. -/
namespace SteinitzPrism.Mesh
noncomputable section
open Finset

variable {n : ℕ}

/-- Unfold the coordinate definitions and close by `ring1`. -/
syntax "vnorm" : tactic
macro_rules
  | `(tactic| vnorm) => `(tactic| (try simp only [dot3, cross3, det3, volEdge, triMom,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_neg, Prod.snd_neg, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]); ring1)

theorem prev_succ (i : Fin n) : prev (succ i) = i := by
  ext
  simp only [prev, succ, Fin.val_mk]
  have hi := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · rw [show i.val + 1 = n by omega, Nat.mod_self, Nat.zero_add,
      Nat.mod_eq_of_lt (show n - 1 < n by omega)]
    omega

theorem succ_prev (i : Fin n) : succ (prev i) = i := by
  ext
  simp only [prev, succ, Fin.val_mk]
  have hi := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h | h
  · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega),
      show n - 1 + 1 = n by omega, Nat.mod_self]
  · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i.val - 1 < n by omega), show i.val - 1 + 1 = i.val by omega,
      Nat.mod_eq_of_lt hi]

def succEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := succ
  invFun := prev
  left_inv := prev_succ
  right_inv := succ_prev

theorem sum_succ (f : Fin n → ℝ) : ∑ i, f (succ i) = ∑ i, f i :=
  Equiv.sum_comp (succEquiv n) f

theorem sum_prev_shift (g : Fin n → Fin n → ℝ) :
    ∑ i, g i (prev i) = ∑ i, g (succ i) i :=
  calc ∑ i, g i (prev i) = ∑ i, g (succ i) (prev (succ i)) :=
        (sum_succ (fun i => g i (prev i))).symm
    _ = ∑ i, g (succ i) i := by simp only [prev_succ]

theorem sum_telescope (f : Fin n → ℝ) : ∑ i, (f (succ i) - f i) = 0 := by
  rw [sum_sub_distrib, sum_succ, sub_self]

theorem volEdge_quad (N a b c d : Vec3) :
    volEdge N (c - a) (d - b) = (det3 N a b + det3 N b c + det3 N c d + det3 N d a) / 2 := by
  vnorm

theorem det3_sub_left (N M a b : Vec3) : det3 (N - M) a b = det3 N a b - det3 M a b := by
  vnorm

/-! ### Cramer vertices -/

theorem dot_smul_right (x w : Vec3) (k : ℝ) : dot3 x (k • w) = k * dot3 x w := by vnorm

theorem dot3_neg_right (x w : Vec3) : dot3 x (-w) = -dot3 x w := by vnorm

theorem meet_dots (A B C : Vec3) (h : det3 A B C ≠ 0) :
    dot3 A (meet A B C 1 1 1) = 1 ∧ dot3 B (meet A B C 1 1 1) = 1 ∧
      dot3 C (meet A B C 1 1 1) = 1 := by
  unfold meet
  simp only [one_smul, dot_smul_right]
  have h1 : dot3 A (cross3 B C + cross3 C A + cross3 A B) = det3 A B C := by vnorm
  have h2 : dot3 B (cross3 B C + cross3 C A + cross3 A B) = det3 A B C := by vnorm
  have h3 : dot3 C (cross3 B C + cross3 C A + cross3 A B) = det3 A B C := by vnorm
  rw [h1, h2, h3, inv_mul_cancel₀ h]
  exact ⟨rfl, rfl, rfl⟩

theorem eq_of_dot_self_zero (u : Vec3) (h : dot3 u u = 0) : u = 0 := by
  obtain ⟨x, y, z⟩ := u
  simp only [dot3] at h
  have hx : x * x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  have hy : y * y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  have hz : z * z = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  rw [mul_self_eq_zero.mp hx, mul_self_eq_zero.mp hy, mul_self_eq_zero.mp hz]
  rfl

/-- Nondegeneracy of an edge from a nonzero vertex determinant. -/
theorem cross_ne_of_det {A B C : Vec3} (h : det3 A B C ≠ 0) :
    dot3 (cross3 B C) (cross3 B C) ≠ 0 := by
  intro h0
  apply h
  have hz : cross3 B C = 0 := eq_of_dot_self_zero _ h0
  unfold det3
  rw [hz]
  simp [dot3]

/-! ### The edge cross identity for unit-tangent planes -/

theorem cross_edge (N M a b : Vec3) (hN : dot3 N N = 1) (hM : dot3 M M = 1)
    (hNa : dot3 N a = 1) (hNb : dot3 N b = 1) (hMa : dot3 M a = 1) (hMb : dot3 M b = 1)
    (hnm : dot3 (cross3 N M) (cross3 N M) ≠ 0) :
    cross3 (b - a) (N - M) = det3 N a b • (N + M) := by
  have hu1 : dot3 (b - a) N = 0 := by linear_combination (norm := vnorm) hNb - hNa
  have hu2 : dot3 (b - a) M = 0 := by linear_combination (norm := vnorm) hMb - hMa
  have P1 : dot3 (cross3 N M) (cross3 N M) • (b - a) =
      dot3 (b - a) (cross3 N M) • cross3 N M := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · linear_combination (norm := vnorm)
        (cross3 (cross3 N M) N).1 * hu2 - (cross3 (cross3 N M) M).1 * hu1
    · linear_combination (norm := vnorm)
        (cross3 (cross3 N M) N).2.1 * hu2 - (cross3 (cross3 N M) M).2.1 * hu1
    · linear_combination (norm := vnorm)
        (cross3 (cross3 N M) N).2.2 * hu2 - (cross3 (cross3 N M) M).2.2 * hu1
  have hb : b - a = (dot3 (b - a) (cross3 N M) / dot3 (cross3 N M) (cross3 N M)) • cross3 N M := by
    rw [div_eq_inv_mul, mul_smul, ← P1, smul_smul, inv_mul_cancel₀ hnm, one_smul]
  have hd : det3 N a b = det3 N a (b - a) := by vnorm
  rw [hd, hb]
  generalize dot3 (b - a) (cross3 N M) / dot3 (cross3 N M) (cross3 N M) = μ
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · linear_combination (norm := vnorm) μ * M.1 * hN + μ * N.1 * hM -
      μ * (N.1 + M.1) * (dot3 N N * hMa + hN - dot3 N M * hNa)
  · linear_combination (norm := vnorm) μ * M.2.1 * hN + μ * N.2.1 * hM -
      μ * (N.2.1 + M.2.1) * (dot3 N N * hMa + hN - dot3 N M * hNa)
  · linear_combination (norm := vnorm) μ * M.2.2 * hN + μ * N.2.2 * hM -
      μ * (N.2.2 + M.2.2) * (dot3 N N * hMa + hN - dot3 N M * hNa)

/-- Both faces at an edge see it at the same oriented height. -/
theorem edge_swap (N M a b : Vec3) (hN : dot3 N N = 1) (hM : dot3 M M = 1)
    (hNa : dot3 N a = 1) (hNb : dot3 N b = 1) (hMa : dot3 M a = 1) (hMb : dot3 M b = 1)
    (hnm : dot3 (cross3 N M) (cross3 N M) ≠ 0) :
    det3 M b a = det3 N a b := by
  have h := congrArg (dot3 a) (cross_edge N M a b hN hM hNa hNb hMa hMb hnm)
  linear_combination (norm := vnorm) h + det3 N a b * hNa + det3 N a b * hMa

/-- The flux of one edge when both adjacent normals move. -/
theorem edge_flux (N M a b a' b' vN vM : Vec3)
    (hC : cross3 (b - a) (N - M) = det3 N a b • (N + M))
    (h1 : dot3 N a' = -dot3 vN a) (h2 : dot3 M a' = -dot3 vM a)
    (h3 : dot3 N b' = -dot3 vN b) (h4 : dot3 M b' = -dot3 vM b) :
    det3 (vN - vM) a b + det3 (N - M) a' b + det3 (N - M) a b' =
      det3 (vN - vM) a b + det3 a' a (N - M) - det3 b' b (N - M) -
        det3 N a b * (dot3 vN a + dot3 vN b) - det3 N a b * (dot3 vM a + dot3 vM b) := by
  have key : det3 (N - M) a' b + det3 (N - M) a b' =
      dot3 (a' + b') (cross3 (b - a) (N - M)) + det3 a' a (N - M) - det3 b' b (N - M) := by
    vnorm
  rw [hC] at key
  have key2 : dot3 (a' + b') (det3 N a b • (N + M)) =
      det3 N a b * (dot3 N a' + dot3 M a' + dot3 N b' + dot3 M b') := by vnorm
  linear_combination key + key2 + det3 N a b * h1 + det3 N a b * h2 + det3 N a b * h3 +
    det3 N a b * h4

/-! ### Planarity and oriented triangles -/

theorem plane_det (N v a b : Vec3) (hN : dot3 N N = 1) (hNa : dot3 N a = 1)
    (hNb : dot3 N b = 1) (hv : dot3 v N = 0) :
    det3 v a b = det3 v N b - det3 v N a := by
  linear_combination (norm := vnorm) (-det3 v (a - N) (b - N)) * hN +
    det3 N (a - N) (b - N) * hv + det3 v N (b - N) * (hNa - hN) +
    det3 v (a - N) N * (hNb - hN)

theorem tangent_decomp (N v : Vec3) (hN : dot3 N N = 1) (hv : dot3 v N = 0) :
    v = cross3 (cross3 N v) N := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · linear_combination (norm := vnorm) (-v.1) * hN + N.1 * hv
  · linear_combination (norm := vnorm) (-v.2.1) * hN + N.2.1 * hv
  · linear_combination (norm := vnorm) (-v.2.2) * hN + N.2.2 * hv

theorem green_quad_aux (N w a b c d : Vec3) :
    det3 N (b - a) (c - a) * (dot3 (cross3 w N) a + dot3 (cross3 w N) b + dot3 (cross3 w N) c) +
      det3 N (c - a) (d - a) * (dot3 (cross3 w N) a + dot3 (cross3 w N) c + dot3 (cross3 w N) d) =
    det3 N a b * (dot3 (cross3 w N) a + dot3 (cross3 w N) b) +
      det3 N b c * (dot3 (cross3 w N) b + dot3 (cross3 w N) c) +
      det3 N c d * (dot3 (cross3 w N) c + dot3 (cross3 w N) d) +
      det3 N d a * (dot3 (cross3 w N) d + dot3 (cross3 w N) a) := by
  vnorm

theorem green_quad (N v a b c d : Vec3) (hN : dot3 N N = 1) (hv : dot3 v N = 0) :
    det3 N (b - a) (c - a) * (dot3 v a + dot3 v b + dot3 v c) +
      det3 N (c - a) (d - a) * (dot3 v a + dot3 v c + dot3 v d) =
    det3 N a b * (dot3 v a + dot3 v b) + det3 N b c * (dot3 v b + dot3 v c) +
      det3 N c d * (dot3 v c + dot3 v d) + det3 N d a * (dot3 v d + dot3 v a) := by
  rw [tangent_decomp N v hN hv]
  exact green_quad_aux N (cross3 N v) a b c d

/-! ### Moments -/

theorem triMom_cap_dot (N v x y : Vec3) (hv : dot3 v N = 0) :
    6 * dot3 v (triMom N N x y) = det3 N x y * (dot3 v x + dot3 v y) := by
  linear_combination (norm := vnorm) det3 N x y * hv

theorem triMom_side_dot (N v a b c d : Vec3) :
    6 * dot3 v (triMom N a b c + triMom N a c d) =
      det3 N (b - a) (c - a) * (dot3 v a + dot3 v b + dot3 v c) +
      det3 N (c - a) (d - a) * (dot3 v a + dot3 v c + dot3 v d) := by
  vnorm

theorem triMom_cap_normal (N x y : Vec3) (hN : dot3 N N = 1) (hx : dot3 N x = 1)
    (hy : dot3 N y = 1) :
    dot3 N (triMom N N x y) = volEdge N x y := by
  linear_combination (norm := vnorm) det3 N x y / 6 * (hN + hx + hy)

theorem triMom_side_normal (N a b c d : Vec3) (ha : dot3 N a = 1) (hb : dot3 N b = 1)
    (hc : dot3 N c = 1) (hd : dot3 N d = 1) :
    dot3 N (triMom N a b c + triMom N a c d) = volEdge N (c - a) (d - b) := by
  linear_combination (norm := vnorm) det3 N (b - a) (c - a) / 6 * (ha + hb + hc) +
    det3 N (c - a) (d - a) / 6 * (ha + hc + hd)

end
end SteinitzPrism.Mesh
