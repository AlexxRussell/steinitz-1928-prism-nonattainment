module

public import PrismProofs.SteinitzPrism.MeshData
public import PrismProofs.SteinitzPrism.CapHeights
public import PrismProofs.SteinitzPrism.SideWeight

@[expose] public section

/-! Transfer the cap-fixed second variation to the signed side charts and
assemble the resulting stationary prism in the given cap frame. -/

namespace SteinitzPrism.Mesh
noncomputable section
open Finset Basic Side

namespace Tilt

/-- Value on the two chart coefficients, with the mixed entry last. -/
def form (x y t s m : ℝ) : ℝ := x ^ 2 * t + 2 * x * y * m + y ^ 2 * s

theorem form_sub (x y t s m u v w : ℝ) :
    form x y t s m - form x y u v w = form x y (t-u) (s-v) (m-w) := by
  unfold form
  ring


/- The four diagonal edge means, evaluated on x f + y e. The mixed
entry 4pq/9 is the same on all four edges. -/
def rightSq (p q x y : ℝ) : ℝ :=
  form x y ((1 + q)^2 / 3 + p^2 / 9) ((1 - q / 3)^2 + p^2 / 3) (4*p*q / 9)

def leftSq (p q x y : ℝ) : ℝ :=
  form x y ((1 - q)^2 / 3 + p^2 / 9) ((-1 - q / 3)^2 + p^2 / 3) (4*p*q / 9)

def upperSq (p q x y : ℝ) : ℝ :=
  form x y ((1 - p / 3)^2 + q^2 / 3) ((1 + p)^2 / 3 + q^2 / 9) (4*p*q / 9)

def lowerSq (p q x y : ℝ) : ℝ :=
  form x y ((-1 - p / 3)^2 + q^2 / 3) ((1 - p)^2 / 3 + q^2 / 9) (4*p*q / 9)

/-- A scalar component of the four cotangent contributions. -/
def cost (sf : SignedFaceVars) (R L U D : ℝ) : ℝ :=
  ((sf.Nsp / bp sf.p sf.q - bp sf.p sf.q) * R +
   (sf.Nsm / bm sf.p sf.q - bm sf.p sf.q) * L +
   (sf.Ntp / ap sf.p sf.q - ap sf.p sf.q) * U +
   (sf.Ntm / am sf.p sf.q - am sf.p sf.q) * D) / 4

theorem t_entry (sf : SignedFaceVars) :
    sf.w - cost sf ((1 + sf.q)^2 / 3 + sf.p^2 / 9) ((1 - sf.q)^2 / 3 + sf.p^2 / 9)
      ((1 - sf.p / 3)^2 + sf.q^2 / 3) ((-1 - sf.p / 3)^2 + sf.q^2 / 3) = sf.Qtt := by
  unfold cost SignedFaceVars.Qtt SignedFaceVars.Mt bp bm ap am a_q
  ring

theorem s_entry (sf : SignedFaceVars) :
    sf.u - cost sf ((1 - sf.q / 3)^2 + sf.p^2 / 3) ((-1 - sf.q / 3)^2 + sf.p^2 / 3)
      ((1 + sf.p)^2 / 3 + sf.q^2 / 9) ((1 - sf.p)^2 / 3 + sf.q^2 / 9) = sf.Qss := by
  unfold cost SignedFaceVars.Qss SignedFaceVars.Ms bp bm ap am a_q
  ring

theorem mixed_entry (sf : SignedFaceVars) :
    sf.v - cost sf (4*sf.p*sf.q / 9) (4*sf.p*sf.q / 9)
      (4*sf.p*sf.q / 9) (4*sf.p*sf.q / 9) = sf.T0 / 6 := by
  unfold cost SignedFaceVars.T0 SignedFaceVars.L0 bp bm ap am a_q
  ring

theorem cost_form (sf : SignedFaceVars) (x y t₁ s₁ m₁ t₂ s₂ m₂ t₃ s₃ m₃ t₄ s₄ m₄ : ℝ) :
    cost sf (form x y t₁ s₁ m₁) (form x y t₂ s₂ m₂)
      (form x y t₃ s₃ m₃) (form x y t₄ s₄ m₄) =
    form x y (cost sf t₁ t₂ t₃ t₄) (cost sf s₁ s₂ s₃ s₄) (cost sf m₁ m₂ m₃ m₄) := by
  unfold cost form
  ring

theorem block (sf : SignedFaceVars) (x y : ℝ) :
    form x y sf.w sf.u sf.v -
        cost sf (rightSq sf.p sf.q x y) (leftSq sf.p sf.q x y)
          (upperSq sf.p sf.q x y) (lowerSq sf.p sf.q x y) =
      form x y sf.Qtt sf.Qss (sf.T0 / 6) := by
  rw [rightSq, leftSq, upperSq, lowerSq, cost_form, form_sub, t_entry, s_entry, mixed_entry]


section Chart

variable {r : Quad}

def velocity (r : Quad) (x y : ℝ) := r.combination y x

theorem velocity_dot (r : Quad) (x y : ℝ) (z : Vec3) :
    dot3 (velocity r x y) z = y * dot3 r.e z + x * dot3 r.f z := by
  rw [velocity, Quad.combination, dot_left_add, dot_left_scale, dot_left_scale]

theorem velocity_normal (r : Quad) (x y : ℝ) :
    dot3 (velocity r x y) r.N = 0 := by
  rw [velocity_dot, Quad.eN, Quad.fN, mul_zero, mul_zero, add_zero]

theorem velocity_square (r : Quad) (B x y : ℝ) :
    dot3 (velocity r x y) (velocity r x y) =
      form x y (r.data B).w (r.data B).u (r.data B).v := by
  rw [velocity, Quad.combo_square]
  simp only [Quad.data, form]
  ring

/-- The two endpoints are parameterized by -1 and +1. -/
theorem affine_mean {a b v w : Vec3} {A B C D : ℝ}
    (ha : dot3 v a = A - B) (hb : dot3 v b = A + B)
    (hc : dot3 w a = C - D) (hd : dot3 w b = C + D) :
    edgeMean a b v w = A*C + B*D/3 := by
  rw [edgeMean, ha, hb, hc, hd]
  ring

def interceptR (p q x y : ℝ) := x * (-p / 3) + y * (1 - q / 3)
def slopeR (p q x y : ℝ) := x * (1 + q) + y * p
def interceptL (p q x y : ℝ) := x * (-p / 3) + y * (-1 - q / 3)
def slopeL (p q x y : ℝ) := x * (1 - q) - y * p

theorem endpointsR (h : Good r) (hc : r.Balance) (x y : ℝ) :
    dot3 (velocity r x y) r.b = interceptR r.p r.q x y - slopeR r.p r.q x y ∧
    dot3 (velocity r x y) r.c = interceptR r.p r.q x y + slopeR r.p r.q x y := by
  obtain ⟨b₁,b₂⟩ := Quad.pair_b h hc
  obtain ⟨c₁,c₂⟩ := Quad.pair_c h hc
  rw [velocity_dot, velocity_dot, b₁, b₂, c₁, c₂, interceptR, slopeR]
  constructor <;> ring

theorem endpointsL (h : Good r) (hc : r.Balance) (x y : ℝ) :
    dot3 (velocity r x y) r.a = interceptL r.p r.q x y - slopeL r.p r.q x y ∧
    dot3 (velocity r x y) r.d = interceptL r.p r.q x y + slopeL r.p r.q x y := by
  obtain ⟨a₁,a₂⟩ := Quad.pair_a h hc
  obtain ⟨d₁,d₂⟩ := Quad.pair_d h hc
  rw [velocity_dot, velocity_dot, a₁, a₂, d₁, d₂, interceptL, slopeL]
  constructor <;> ring

theorem mean_reverse (a b v w : Vec3) : edgeMean b a v w = edgeMean a b v w := by
  unfold edgeMean
  ring

theorem right_mean (h : Good r) (hc : r.Balance) (x y : ℝ) :
    edgeMean r.b r.c (velocity r x y) (velocity r x y) = rightSq r.p r.q x y := by
  obtain ⟨h₁,h₂⟩ := endpointsR h hc x y
  rw [affine_mean h₁ h₂ h₁ h₂, rightSq, form, interceptR, slopeR]
  ring

theorem left_mean (h : Good r) (hc : r.Balance) (x y : ℝ) :
    edgeMean r.d r.a (velocity r x y) (velocity r x y) = leftSq r.p r.q x y := by
  obtain ⟨h₁,h₂⟩ := endpointsL h hc x y
  rw [mean_reverse, affine_mean h₁ h₂ h₁ h₂, leftSq, form, interceptL, slopeL]
  ring

theorem upper_mean (h : Good r) (hc : r.Balance) (x y : ℝ) :
    edgeMean r.c r.d (velocity r x y) (velocity r x y) = upperSq r.p r.q x y := by
  obtain ⟨c₁,c₂⟩ := Quad.pair_c h hc
  obtain ⟨d₁,d₂⟩ := Quad.pair_d h hc
  rw [edgeMean, velocity_dot, velocity_dot, c₁, c₂, d₁, d₂, upperSq, form]
  ring

theorem lower_mean (h : Good r) (hc : r.Balance) (x y : ℝ) :
    edgeMean r.a r.b (velocity r x y) (velocity r x y) = lowerSq r.p r.q x y := by
  obtain ⟨a₁,a₂⟩ := Quad.pair_a h hc
  obtain ⟨b₁,b₂⟩ := Quad.pair_b h hc
  rw [edgeMean, velocity_dot, velocity_dot, a₁, a₂, b₁, b₂, lowerSq, form]
  ring

end Chart


/- Separate the self contribution of an edge from its mixed product.
The orientation of each self term agrees with the cyclic order of that
face, including the edge d → a of the next side. -/
def penalty (N M a b v : Vec3) :=
  dot3 N M * weight N M a b * edgeMean a b v v

theorem flip (N M a b v : Vec3) :
    penalty N M b a v = penalty N M a b v := by
  unfold penalty
  rw [reverse_weight, swap_weight M N, mean_reverse a b]

theorem penalty_zero (N M a b : Vec3) : penalty N M a b 0 = 0 := by
  have hz (z : Vec3) : dot3 0 z = 0 := (dot_symm _ _).trans (dot_zero z)
  simp only [penalty, edgeMean, hz, mul_zero, add_zero, zero_div]

variable {n : ℕ} {P : Planes n}

theorem split_edge (P : Planes n) (v : Face n → Vec3) (i j : Face n) (a b : Vec3) :
    edgeTerm P v i j a b =
      2 * (weight (P.normal i) (P.normal j) a b * edgeMean a b (v i) (v j))
        - penalty (P.normal i) (P.normal j) a b (v i)
        - penalty (P.normal j) (P.normal i) b a (v j) := by
  unfold penalty
  rw [reverse_weight (P.normal j), dot_symm (P.normal j), mean_reverse a b]
  simp only [edgeTerm, weight]
  ring

theorem cap_term (P : Planes n) (v : Face n → Vec3) (hz : ∀ s, v (cap s) = 0)
    (s : Bool) (i : Fin n) (a b : Vec3) :
    edgeTerm P v (cap s) (side i) a b =
      -penalty (P.normal (side i)) (P.normal (cap s)) a b (v (side i)) := by
  have h0 (z : Vec3) : dot3 0 z = 0 := (dot_symm _ _).trans (dot_zero z)
  rw [split_edge, hz, penalty_zero, flip _ _ a b]
  simp only [edgeMean, h0, mul_zero, zero_mul, add_zero, zero_div, sub_zero, zero_sub]

def paired (P : Planes n) (v : Face n → Vec3) (i : Fin n) :=
  weight (shape P i).N (P.normal (side (succ i))) (shape P i).b (shape P i).c *
    edgeMean (shape P i).b (shape P i).c (v (side i)) (v (side (succ i)))

def rightCost (P : Planes n) (v : Face n → Vec3) (i : Fin n) :=
  penalty (shape P i).N (P.normal (side (succ i))) (shape P i).b (shape P i).c (v (side i))

def leftCost (P : Planes n) (v : Face n → Vec3) (i : Fin n) :=
  penalty (shape P i).N (P.normal (side (prev i))) (shape P i).d (shape P i).a (v (side i))

def upperCost (P : Planes n) (v : Face n → Vec3) (i : Fin n) :=
  penalty (shape P i).N (P.normal (cap true)) (shape P i).c (shape P i).d (v (side i))

def lowerCost (P : Planes n) (v : Face n → Vec3) (i : Fin n) :=
  penalty (shape P i).N (P.normal (cap false)) (shape P i).a (shape P i).b (v (side i))

def diagonal (P : Planes n) (v : Face n → Vec3) (i : Fin n) :=
  area P (side i) * dot3 (v (side i)) (v (side i)) -
    (rightCost P v i + leftCost P v i + upperCost P v i + lowerCost P v i)

theorem edges_at (P : Planes n) (v : Face n → Vec3) (hz : ∀ s, v (cap s) = 0)
    (i : Fin n) :
    edgeTerm P v (side i) (side (succ i)) (vertex P false i) (vertex P true i)
      + ∑ s : Bool, edgeTerm P v (cap s) (side i) (vertex P s (prev i)) (vertex P s i) =
    2 * paired P v i - rightCost P v i - leftCost P v (succ i)
      - upperCost P v i - lowerCost P v i := by
  rw [split_edge, Fintype.sum_bool, cap_term P v hz, cap_term P v hz]
  simp only [paired, rightCost, leftCost, upperCost, lowerCost, shape, prev_next]
  rw [flip _ _ (vertex P true i) (vertex P true (prev i))]
  ring

theorem decompose (hn : 0 < n) (P : Planes n) (v : Face n → Vec3) (hz : ∀ s, v (cap s) = 0) :
    variation P v = (∑ i, diagonal P v i) + 2 * ∑ i, paired P v i := by
  have shift : (∑ i, leftCost P v (succ i)) = ∑ i, leftCost P v i :=
    Equiv.sum_comp (Equiv.ofBijective (nextFin hn) (nextFin_bijective hn)) (leftCost P v)
  rw [variation, Flux.sum_faces, hz, hz, dot_zero, mul_zero, mul_zero, add_zero, zero_add]
  simp only [edges_at P v hz, diagonal, sum_sub_distrib, sum_add_distrib, shift, ← mul_sum]
  ring


/- The two adjacent charts give the same length divided by sine.
Keep B arbitrary throughout the variation calculation. -/
theorem weight_right (h : OpenPrism P) (ht : Tangent P) (hc : Centered P) (B : ℝ) (i : Fin n) :
    weight (shape P i).N (P.normal (side (succ i))) (shape P i).b (shape P i).c =
      (shape P i).F * ((shape P i).data B).Ap / 4 := by
  rw [((Quad.right_edge (good h ht i) (balance hc i)).ratio (adj_right h ht i)).1,
    Quad.right_square _ B, Quad.area_diagonal, SignedFaceVars.Ap]
  simp only [Quad.data]
  ring

theorem weight_left (h : OpenPrism P) (ht : Tangent P) (hc : Centered P) (B : ℝ) (i : Fin n) :
    weight (shape P i).N (P.normal (side (prev i))) (shape P i).d (shape P i).a =
      (shape P i).F * ((shape P i).data B).Am / 4 := by
  rw [((Quad.left_edge (good h ht i) (balance hc i)).ratio (adj_left h ht i)).1,
    Quad.left_square _ B, Quad.area_diagonal, SignedFaceVars.Am]
  simp only [Quad.data]
  ring

theorem edge_match (h : OpenPrism P) (ht : Tangent P) (hc : Centered P) (B : ℝ) (i : Fin n) :
    (shape P i).F * ((shape P i).data B).Ap =
    (shape P (succ i)).F * ((shape P (succ i)).data B).Am := by
  have he : (shape P i).F * ((shape P i).data B).Ap / 4 =
      (shape P (succ i)).F * ((shape P (succ i)).data B).Am / 4 := by
    rw [← weight_right h ht hc, ← weight_left h ht hc, reverse_weight]
    simp only [shape, prev_next]
  linarith only [he]

def motion (P : Planes n) (α β : Fin n → ℝ) : Face n → Vec3
  | .inl _ => 0
  | .inr i => velocity (shape P i) (α i) (β i)

theorem motion_side (P : Planes n) (α β : Fin n → ℝ) (i : Fin n) :
    motion P α β (side i) = velocity (shape P i) (α i) (β i) := rfl

theorem motion_tangent (P : Planes n) (α β : Fin n → ℝ) (j : Face n) :
    dot3 (motion P α β j) (P.normal j) = 0 := by
  cases j with
  | inl s => exact (dot_symm 0 _).trans (dot_zero _)
  | inr i => exact velocity_normal (shape P i) (α i) (β i)

def coupling (r t : Quad) (B x y z w : ℝ) : ℝ :=
  (r.F * (r.data B).Ap / 4) *
    (interceptR r.p r.q x y * interceptL t.p t.q z w +
      slopeR r.p r.q x y * slopeL t.p t.q z w / 3)

theorem paired_eq (h : OpenPrism P) (ht : Tangent P) (hc : Centered P)
    (B : ℝ) (α β : Fin n → ℝ) (i : Fin n) :
    paired P (motion P α β) i =
      coupling (shape P i) (shape P (succ i)) B (α i) (β i) (α (succ i)) (β (succ i)) := by
  obtain ⟨h₁,h₂⟩ := endpointsR (good h ht i) (balance hc i) (α i) (β i)
  obtain ⟨h₃,h₄⟩ := endpointsL (good h ht (succ i)) (balance hc (succ i))
    (α (succ i)) (β (succ i))
  have ha : (shape P (succ i)).a = (shape P i).b := by simp only [shape, prev_next]
  have hd : (shape P (succ i)).d = (shape P i).c := by simp only [shape, prev_next]
  rw [ha] at h₃
  rw [hd] at h₄
  rw [paired, coupling, weight_right h ht hc B, motion_side, motion_side, affine_mean h₁ h₂ h₃ h₄]

theorem penalties_eq (h : OpenPrism P) (ht : Tangent P) (hc : Centered P)
    (B : ℝ) (α β : Fin n → ℝ) (i : Fin n) :
    let v := motion P α β
    let r := shape P i
    rightCost P v i + leftCost P v i + upperCost P v i + lowerCost P v i =
      r.F * cost (r.data B) (rightSq r.p r.q (α i) (β i)) (leftSq r.p r.q (α i) (β i))
        (upperSq r.p r.q (α i) (β i)) (lowerSq r.p r.q (α i) (β i)) := by
  have g := good h ht i
  have c := balance hc i
  simp only [rightCost, leftCost, upperCost, lowerCost, penalty, motion_side]
  rw [((Quad.right_edge g c).ratio (adj_right h ht i)).2,
      ((Quad.left_edge g c).ratio (adj_left h ht i)).2,
      ((Quad.upper_edge g c).ratio (adj_upper h ht i)).2,
      ((Quad.lower_edge g c).ratio (adj_lower h ht i)).2]
  rw [Quad.right_square _ B, Quad.left_square _ B, Quad.upper_square _ B, Quad.lower_square _ B,
      right_mean g c, left_mean g c, upper_mean g c, lower_mean g c, Quad.area_diagonal, cost]
  simp only [Quad.data]
  ring

theorem diagonal_eq (h : OpenPrism P) (ht : Tangent P) (hc : Centered P)
    (B : ℝ) (α β : Fin n → ℝ) (i : Fin n) :
    let r := shape P i
    let sf := r.data B
    diagonal P (motion P α β) i = r.F * form (α i) (β i) sf.Qtt sf.Qss (sf.T0 / 6) := by
  dsimp only
  rw [diagonal, penalties_eq h ht hc B, motion_side, velocity_square _ B,
    show area P (side i) = (shape P i).F from rfl, ← mul_sub]
  exact congrArg ((shape P i).F * ·) (block ((shape P i).data B) (α i) (β i))


private theorem double_weight (F z : ℝ) : F * z = 2 * (F / 2 * z) := by ring

/-- Exact conversion with the normalization of prismQSide. -/
theorem variation_eq (hn : 0 < n) (h : OpenPrism P) (ht : Tangent P) (hc : Centered P)
    (B : ℝ) (α β : Fin n → ℝ) :
    variation P (motion P α β) =
      2 * prismQSide hn (fun i => (shape P i).F) (fun i => (shape P i).data B) α β := by
  rw [decompose hn P _ (fun _ => rfl), prismQSide, mul_add (2 : ℝ)]
  apply congrArg₂ (· + ·)
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [diagonal_eq h ht hc B]
    exact double_weight _ _
  · apply congrArg ((2 : ℝ) * ·)
    apply sum_congr rfl
    intro i _
    exact paired_eq h ht hc B α β i

theorem psd (hn : 0 < n) (h : OpenPrism P) (ht : Tangent P) (hc : Centered P)
    (hs : Stable P) (B : ℝ) (α β : Fin n → ℝ) :
    0 ≤ prismQSide hn (fun i => (shape P i).F) (fun i => (shape P i).data B) α β := by
  have hv := hs (motion P α β) (motion_tangent P α β) (fun _ => rfl)
  rw [variation_eq hn h ht hc B] at hv
  exact nonneg_of_mul_nonneg_right hv two_pos

end Tilt

variable {n : ℕ} {P : Planes n}


private theorem top_sum (h : OpenPrism P) (ht : Tangent P) (hc : Centered P) (r : Fin n) :
    area P (cap true) = ∑ i, (shape P i).F * ap (shape P i).p (shape P i).q / 4 := by
  rw [triangle_sum P true r]
  exact sum_congr rfl (fun i _ => upper_area h ht hc i)

private theorem bottom_sum (h : OpenPrism P) (ht : Tangent P) (hc : Centered P) (r : Fin n) :
    area P (cap false) = ∑ i, (shape P i).F * am (shape P i).p (shape P i).q / 4 := by
  rw [triangle_sum P false r]
  exact sum_congr rfl (fun i _ => lower_area h ht hc i)

private theorem top_third (h : OpenPrism P) (ht : Tangent P) (hc : Centered P) (i : Fin n) :
    (shape P i).F * ap (shape P i).p (shape P i).q / 4 ≤ area P (cap true) / 3 := by
  rw [← upper_area h ht hc i]
  exact Cap.cap_triangle h ht hc true (prev i)

private theorem bottom_third (h : OpenPrism P) (ht : Tangent P) (hc : Centered P) (i : Fin n) :
    (shape P i).F * am (shape P i).p (shape P i).q / 4 ≤ area P (cap false) / 3 := by
  rw [← lower_area h ht hc i]
  exact Cap.cap_triangle h ht hc false (prev i)

private theorem closure_in_frame (h : OpenPrism P) (ht : Tangent P)
    {b c : ℝ} (hp : P.normal (cap true) = (b,0,c)) (hm : P.normal (cap false) = (b,0,-c))
    (v : Vec3) :
    area P (cap true) * dot3 v (b,0,c) + area P (cap false) * dot3 v (b,0,-c)
      + ∑ i, (shape P i).F * dot3 v (shape P i).N = 0 := by
  have he := Flux.minkowski h ht v
  rw [Flux.sum_faces, hp, hm] at he
  exact he

private theorem second_in_frame (h : OpenPrism P) (ht : Tangent P) (hc : Centered P)
    {b c : ℝ} (hp : P.normal (cap true) = (b,0,c)) (hm : P.normal (cap false) = (b,0,-c))
    (v : Vec3) :
    area P (cap true) * dot3 v (b,0,c) ^ 2 + area P (cap false) * dot3 v (b,0,-c) ^ 2
      + ∑ i, (shape P i).F * dot3 v (shape P i).N ^ 2 = volume P * dot3 v v := by
  have he := Flux.second h ht hc v
  rw [Flux.sum_faces, hp, hm] at he
  exact he


/-- Use the raw Cramer vertices in each side chart. All cap and side
areas, and in particular the volume, are those of the input mesh. -/
def stationaryOfFrame (hn : 6 ≤ n) (P : Planes n) (h : OpenPrism P) (ht : Tangent P)
    (hc : Centered P) (b c : ℝ) (hb : 0 ≤ b) (hcpos : 0 < c)
    (hp : P.normal (cap true) = (b,0,c)) (hm : P.normal (cap false) = (b,0,-c))
    (hs : Stable P) : StationaryUnitPrism n where
  hn6 := hn
  V := volume P
  hVpos := volume_positive h ht
  b := b
  c_cap := c
  hb0 := hb
  hc_pos := hcpos
  hbc := by
    have hu := h.unit (cap true)
    rw [hp] at hu
    simpa only [dot3, mul_zero, add_zero, pow_two] using hu
  Fp := area P (cap true)
  Fm := area P (cap false)
  hFp_pos := Cap.area_positive h true
  hFm_pos := Cap.area_positive h false
  hcap_mid := Cap.middle h ht hc hb hp hm
  N := fun i => (shape P i).N
  hN_unit := fun i => (good h ht i).unit
  F := fun i => (shape P i).F
  hF_pos := fun i => Quad.area_pos (good h ht i)
  p := fun i => (shape P i).p
  q := fun i => (shape P i).q
  hpq := fun i => Quad.inside (good h ht i)
  Us := fun i => (shape P i).U
  Vs := fun i => (shape P i).V
  es := fun i => (shape P i).e
  et := fun i => (shape P i).f
  hUsN := fun i => (dot_symm _ _).trans (Quad.Uperp (good h ht i))
  hVsN := fun i => (dot_symm _ _).trans (Quad.Vperp (good h ht i))
  hesN := fun i => (shape P i).eN
  hetN := fun i => (shape P i).fN
  hesUs := fun i => Quad.eU (good h ht i)
  hesVs := fun i => (shape P i).eV
  hetUs := fun i => (shape P i).fU
  hetVs := fun i => Quad.fV (good h ht i)
  hF_area := fun i => Quad.cross_sq (good h ht i)
  dp_g := fun i => (shape P i).delta (P.normal (cap true))
  dm_g := fun i => (shape P i).delta (P.normal (cap false))
  kp_g := fun i => (shape P i).upperK (P.normal (cap true))
  km_g := fun i => (shape P i).lowerK (P.normal (cap false))
  hdp_pos := fun i => (Quad.upper_edge (good h ht i) (balance hc i)).angle (adj_upper h ht i)
  hdm_pos := fun i => (Quad.lower_edge (good h ht i) (balance hc i)).angle (adj_lower h ht i)
  hdp_eq := fun i => Quad.upper_delta (good h ht i) _
  hdm_eq := fun i => Quad.lower_delta (good h ht i) _
  hNp_decomp := fun i => hp.symm.trans (Quad.upper_normal (good h ht i) (balance hc i) (adj_upper h ht i))
  hNm_decomp := fun i => hm.symm.trans (Quad.lower_normal (good h ht i) (balance hc i) (adj_lower h ht i))
  hFp_tri := top_sum h ht hc ⟨0, by omega⟩
  hFm_tri := bottom_sum h ht hc ⟨0, by omega⟩
  hTp_le := top_third h ht hc
  hTm_le := bottom_third h ht hc
  hcap_mom_p := height_moment ht hc hp hm true ⟨0, by omega⟩ _ _ _
    (heights_top h ht hc hp hm) (upper_area h ht hc)
  hcap_mom_m := height_moment ht hc hp hm false ⟨0, by omega⟩ _ _ _
    (heights_bottom h ht hc hp hm) (lower_area h ht hc)
  hcap_vert_p := fun i => height_max h ht hc hp hm (heights_top h ht hc hp hm i)
  hcap_vert_m := fun i => height_max h ht hc hp hm (heights_bottom h ht hc hp hm i)
  hS_eq_3V := Flux.surface_sum ht
  hMink := closure_in_frame h ht hp hm
  hSecondMom := second_in_frame h ht hc hp hm
  hEdgeSym := fun i => Tilt.edge_match h ht hc (b ^ 2) i
  hQ_psd := Tilt.psd (by omega) h ht hc hs (b ^ 2)

/-- The data implication in the open-mesh reduction. -/
theorem fromMesh (hn : 6 ≤ n) (P : Planes n) (h : OpenPrism P) (ht : Tangent P)
    (hc : Centered P) (hf : Framed P) (hs : Stable P) :
    ∃ Q : StationaryUnitPrism n, Q.V = volume P := by
  obtain ⟨b,c,hb,hcpos,hp,hm⟩ := hf
  exact ⟨stationaryOfFrame hn P h ht hc b c hb hcpos hp hm hs, rfl⟩

end
end SteinitzPrism.Mesh
