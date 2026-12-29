module

public import PrismProofs.SteinitzPrism.MeshData
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! Elementary identities for the coordinate interface. -/
namespace SteinitzPrism.Mesh
noncomputable section
namespace SphereProof
open Finset

theorem dot_add (a b c : Vec3) : dot3 a (b+c) = dot3 a b + dot3 a c := by
  simp [dot3]
  ring

theorem dot_sub (a b c : Vec3) : dot3 a (b-c) = dot3 a b - dot3 a c := by
  simp [dot3]
  ring

theorem dot_smul (a b : Vec3) (t : ℝ) : dot3 a (t • b) = t * dot3 a b := by
  simp [dot3]
  ring

theorem dot_zero (a : Vec3) : dot3 a 0 = 0 := by simp [dot3]

theorem dot_sum {ι : Type} [Fintype ι] (a : Vec3) (X : ι → Vec3) :
    dot3 a (∑ i, X i) = ∑ i, dot3 a (X i) := by
  let L : Vec3 →+ ℝ := ⟨⟨dot3 a, dot_zero a⟩, dot_add a⟩
  exact map_sum L X univ

theorem d_add (N a b c : Vec3) : det3 N (a+b) c = det3 N a c + det3 N b c := by
  simp [det3, dot3, cross3]
  ring

theorem d_sub (N a b c : Vec3) : det3 N (a-b) c = det3 N a c - det3 N b c := by
  simp [det3, dot3, cross3]
  ring

theorem d_smul (N a b : Vec3) (t : ℝ) : det3 N (t • a) b = t * det3 N a b := by
  simp [det3, dot3, cross3]
  ring

theorem d_swap (N a b : Vec3) : det3 N a b = - det3 N b a := by
  unfold det3 dot3 cross3
  ring

theorem d_rot (a b c : Vec3) : det3 a b c = det3 b c a := by
  unfold det3 dot3 cross3
  ring

theorem d_same (N a : Vec3) : det3 N a a = 0 := by linarith [d_swap N a a]

theorem d_radd (N a b c : Vec3) : det3 N a (b+c) = det3 N a b + det3 N a c := by
  rw [d_swap, d_add, d_swap N b, d_swap N c]
  ring

theorem d_rsub (N a b c : Vec3) : det3 N a (b-c) = det3 N a b - det3 N a c := by
  rw [d_swap, d_sub, d_swap N b, d_swap N c]
  ring

theorem d_rsmul (N a b : Vec3) (t : ℝ) : det3 N a (t • b) = t * det3 N a b := by
  rw [d_swap, d_smul, d_swap N b]
  ring

theorem d_zero (N a : Vec3) : det3 N a 0 = 0 := by simp [det3, cross3, dot3]

theorem d_relation (N u a b c : Vec3) :
    det3 N u c * det3 N a b =
    det3 N u a * det3 N c b + det3 N u b * det3 N a c := by
  unfold det3 dot3 cross3
  ring

theorem normal_det (N a b c : Vec3) (hN : dot3 N N = 1) (hc : dot3 N c = 0) :
    dot3 N a * det3 N b c - dot3 N b * det3 N a c = det3 a b c := by
  have h : dot3 N a * det3 N b c - dot3 N b * det3 N a c + dot3 N c * det3 N a b =
      dot3 N N * det3 a b c := by
    unfold det3 dot3 cross3
    ring
  rw [hc, zero_mul, add_zero, hN, one_mul] at h
  exact h

theorem d_cross (N a x : Vec3) (hN : dot3 N N = 1) (hx : dot3 N x = 0) :
    det3 N (cross3 N a) x = - dot3 a x := by
  calc
    _ = dot3 N a * dot3 N x - dot3 N N * dot3 a x := by
      unfold det3 dot3 cross3
      ring
    _ = _ := by rw [hN, hx]; ring

theorem decomp (a b c x : Vec3) :
    (det3 a b c) • x =
    dot3 a x • cross3 b c + dot3 b x • cross3 c a + dot3 c x • cross3 a b := by
  ext <;> simp [det3, dot3, cross3] <;> ring

theorem meet_of_dot (a b c x : Vec3) (h : det3 a b c ≠ 0) :
    meet a b c (dot3 a x) (dot3 b x) (dot3 c x) = x := by
  rw [meet, ← decomp, inv_smul_smul₀ h]

theorem meet_eqs (a b c : Vec3) (x y z : ℝ) (h : det3 a b c ≠ 0) :
    dot3 a (meet a b c x y z) = x ∧ dot3 b (meet a b c x y z) = y ∧
    dot3 c (meet a b c x y z) = z := by
  have hab : dot3 a (cross3 a b) = 0 := by rw [← det3, ← d_rot, d_same]
  have hca : dot3 a (cross3 c a) = 0 := by rw [← det3, d_rot, d_same]
  have hbc : dot3 b (cross3 b c) = 0 := by rw [← det3, ← d_rot, d_same]
  have hba : dot3 b (cross3 a b) = 0 := by rw [← det3, d_rot, d_same]
  have hac : dot3 c (cross3 c a) = 0 := by rw [← det3, ← d_rot, d_same]
  have hcb : dot3 c (cross3 b c) = 0 := by rw [← det3, d_rot, d_same]
  simp only [meet, dot_smul, dot_add, hab, hca, hbc, hba, hac, hcb, mul_zero,
    add_zero, zero_add]
  change (det3 a b c)⁻¹ * (x * det3 a b c) = x ∧ (det3 a b c)⁻¹ * (y * det3 b c a) = y ∧
    (det3 a b c)⁻¹ * (z * det3 c a b) = z
  rw [← d_rot a b c, d_rot c a b]
  constructor
  · field_simp
  constructor <;> field_simp

variable {n : ℕ}

theorem ps (i : Fin n) : prev (succ i) = i := by
  apply Fin.ext
  unfold prev succ
  dsimp
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · rw [show i.val + 1 = n by omega, Nat.mod_self, zero_add, show n - 1 = i.val by omega,
      Nat.mod_eq_of_lt i.isLt]

theorem sp (i : Fin n) : succ (prev i) = i := by
  apply Fin.ext
  unfold prev succ
  dsimp
  by_cases h : i.val = 0
  · rw [h, zero_add, Nat.mod_eq_of_lt (show n-1 < n by omega),
      show n - 1 + 1 = n by omega, Nat.mod_self]
  · rw [show i.val + n - 1 = i.val - 1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i.val-1 < n by omega), show i.val - 1 + 1 = i.val by omega,
      Nat.mod_eq_of_lt i.isLt]

def cycle (n : ℕ) : Equiv.Perm (Fin n) := ⟨succ, prev, ps, sp⟩

theorem sne (hn : 3 ≤ n) (i : Fin n) : succ i ≠ i := by
  intro he
  have h := congrArg Fin.val he
  change (i.val + 1) % n = i.val at h
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at h
    omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self] at h
    omega

theorem pne (hn : 3 ≤ n) (i : Fin n) : prev i ≠ i := by
  intro he
  exact sne hn i (by simpa only [he] using sp i)

theorem ssp (hn : 3 ≤ n) (i : Fin n) : succ i ≠ prev i := by
  intro he
  have h := congrArg Fin.val (show succ (succ i) = i by rw [he, sp])
  change ((i.val+1)%n + 1)%n = i.val at h
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at h
    by_cases hj : i.val + 1 + 1 < n
    · rw [Nat.mod_eq_of_lt hj] at h
      omega
    · rw [show i.val + 1 + 1 = n by omega, Nat.mod_self] at h
      omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h
    omega

abbrev Lvl (n : ℕ) := Face n → ℝ
def atLevel (P : Planes n) (a : Lvl n) : Planes n := ⟨P.normal, a⟩
def V (P : Planes n) (a : Lvl n) (s : Bool) (i : Fin n) := vertex (atLevel P a) s i
def shift (P : Planes n) (z : Vec3) : Lvl n := fun j => dot3 (P.normal j) z

variable {P : Planes n}

theorem regular (hp : OpenPrism P) (s : Bool) (i : Fin n) :
    det3 (P.normal (cap s)) (P.normal (side i)) (P.normal (side (succ i))) ≠ 0 := by
  intro hz
  have ho := hp.orient s i
  rw [hz, mul_zero] at ho
  exact lt_irrefl _ ho

theorem V_eq (hp : OpenPrism P) (a : Lvl n) (s : Bool) (i : Fin n) (j : Face n)
    (hj : incident s i j) : dot3 (P.normal j) (V P a s i) = a j := by
  have h := meet_eqs _ _ _ (a (cap s)) (a (side i)) (a (side (succ i))) (regular hp s i)
  rcases hj with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem V_shift (hp : OpenPrism P) (z : Vec3) (s : Bool) (i : Fin n) :
    V P (shift P z) s i = z := meet_of_dot _ _ _ _ (regular hp s i)

theorem V_add (P : Planes n) (a b : Lvl n) (s : Bool) (i : Fin n) :
    V P (a+b) s i = V P a s i + V P b s i := by
  simp only [V, vertex, atLevel, meet, Pi.add_apply, add_smul, smul_add]
  abel

theorem V_smul (P : Planes n) (t : ℝ) (a : Lvl n) (s : Bool) (i : Fin n) :
    V P (t • a) s i = t • V P a s i := by
  simp only [V, vertex, atLevel, meet, Pi.smul_apply, smul_eq_mul]
  module

end SphereProof
end
end SteinitzPrism.Mesh

/-! Mixed area for polygons with parallel corresponding sides.
The proof uses a projection for which no edge is horizontal. -/
namespace SteinitzPrism.Mesh
noncomputable section
namespace SphereProof
open Finset

variable {ι : Type} [Fintype ι]
def edge (r : Equiv.Perm ι) (x : ι → Vec3) (i : ι) := x (r i) - x i

def mix (N : Vec3) (r : Equiv.Perm ι) (x y : ι → Vec3) : ℝ :=
  ∑ i, det3 N (x i) (edge r y i) / 2

theorem mix_area (N : Vec3) (r : Equiv.Perm ι) (x : ι → Vec3) :
    mix N r x x = ∑ i, det3 N (x i) (x (r i)) / 2 := by
  simp only [mix, edge, d_rsub, d_same, sub_zero]

theorem mix_add (N : Vec3) (r : Equiv.Perm ι) (x y z : ι → Vec3) :
    mix N r (x+y) z = mix N r x z + mix N r y z := by
  simp only [mix, Pi.add_apply, d_add, add_div, sum_add_distrib]

theorem mix_smul (N : Vec3) (r : Equiv.Perm ι) (t : ℝ) (x y : ι → Vec3) :
    mix N r (t • x) y = t * mix N r x y := by
  simp only [mix, Pi.smul_apply, d_smul, mul_div_assoc, mul_sum]

theorem mix_sub (N : Vec3) (r : Equiv.Perm ι) (x y z : ι → Vec3) :
    mix N r (x-y) z = mix N r x z - mix N r y z := by
  simp only [mix, Pi.sub_apply, d_sub, sub_div, sum_sub_distrib]

theorem mix_rsub (N : Vec3) (r : Equiv.Perm ι) (x y z : ι → Vec3) :
    mix N r x (y-z) = mix N r x y - mix N r x z := by
  have he : ∀ i, edge r (y-z) i = edge r y i - edge r z i := by
    intro i
    simp only [edge, Pi.sub_apply]
    abel
  simp only [mix, he, d_rsub, sub_div, sum_sub_distrib]

theorem mix_rsmul (N : Vec3) (r : Equiv.Perm ι) (t : ℝ) (x y : ι → Vec3) :
    mix N r x (t • y) = t * mix N r x y := by
  simp only [mix, edge, Pi.smul_apply, ← smul_sub, d_rsmul, mul_div_assoc, mul_sum]

theorem mix_const (N : Vec3) (r : Equiv.Perm ι) (z : Vec3) (x : ι → Vec3) :
    mix N r (fun _ => z) x = 0 := by
  simp only [mix, edge, d_rsub, sub_div, sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp r (fun i => det3 N z (x i) / 2))

theorem mix_rconst (N : Vec3) (r : Equiv.Perm ι) (z : Vec3) (x : ι → Vec3) :
    mix N r x (fun _ => z) = 0 := by
  simp [mix, edge, d_zero]

theorem mix_symm (N : Vec3) (r : Equiv.Perm ι) (x y : ι → Vec3)
    (he : ∀ i, det3 N (edge r x i) (edge r y i) = 0) :
    mix N r x y = mix N r y x := by
  have ht := Equiv.sum_comp r (fun i => det3 N (x i) (y i) / 2)
  change ∑ i, det3 N (x (r i)) (y (r i)) / 2 = ∑ i, det3 N (x i) (y i) / 2 at ht
  apply sub_eq_zero.mp
  rw [← sub_eq_zero.mpr ht]
  unfold mix
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hi := he i
  simp only [edge, d_sub, d_rsub] at hi ⊢
  rw [d_swap N (y i) (x (r i)), d_swap N (y i) (x i)]
  linarith

structure LeftPolygon (N : Vec3) (r : Equiv.Perm ι) (x : ι → Vec3) : Prop where
  turn : ∀ i, 0 < det3 N (edge r x (r.symm i)) (edge r x i)
  left : ∀ i j, j ≠ i → j ≠ r i → 0 < det3 N (edge r x i) (x j - x i)

variable {N : Vec3} {r : Equiv.Perm ι} {x : ι → Vec3}

omit [Fintype ι] in
theorem LeftPolygon.weak (h : LeftPolygon N r x) (i j : ι) :
    0 ≤ det3 N (edge r x i) (x j - x i) := by
  by_cases h1 : j = i
  · rw [h1, sub_self, d_zero]
  by_cases h2 : j = r i
  · rw [h2]
    exact (d_same N (edge r x i)).symm.le
  exact (h.left _ _ h1 h2).le

theorem LeftPolygon.pos [Nonempty ι] (h : LeftPolygon N r x) :
    0 < mix N r x x := by
  let j := Classical.arbitrary ι
  rw [← sub_zero (mix N r x x), ← mix_const N r (x (r.symm j)) x, ← mix_sub, mix_const, mix]
  apply sum_pos'
  · intro i _
    simp only [Pi.sub_apply]
    rw [d_swap, d_rsub]
    have hw := h.weak i (r.symm j)
    rw [d_rsub] at hw
    linarith
  · refine ⟨j, mem_univ j, ?_⟩
    have ht := h.turn j
    have es : edge r x (r.symm j) = x j - x (r.symm j) := by simp [edge]
    rw [es] at ht
    exact half_pos ht

omit [Fintype ι] in
/-- Avoid finitely many bad directions. -/
theorem project (h : LeftPolygon N r x) (s : Finset ι) :
    ∃ u : Vec3, ∀ i ∈ s, det3 N u (edge r x i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨u, hu⟩ := ih
    let v := edge r x (r.symm i)
    obtain ⟨t, ht⟩ := ( (insert i s).image (fun j =>
      -det3 N u (edge r x j) / det3 N v (edge r x j)) ).exists_notMem
    refine ⟨u + t • v, ?_⟩
    intro j hj hz
    rw [d_add, d_smul] at hz
    by_cases hv : det3 N v (edge r x j) = 0
    · rcases mem_insert.mp hj with rfl | hjs
      · exact (h.turn _).ne' hv
      · rw [hv, mul_zero, add_zero] at hz
        exact hu j hjs hz
    · apply ht
      exact mem_image.mpr ⟨j,hj,(div_eq_iff hv).mpr (by linarith)⟩

omit [Fintype ι] in
/-- A strict local height extremum is also a strict global extremum. -/
theorem extrema (h : LeftPolygon N r x) (u : Vec3) (i j : ι) (hj : j ≠ i)
    (hp : det3 N u (edge r x (r.symm i)) * det3 N u (edge r x i) < 0) :
    0 < det3 N u (x j - x i) * det3 N u (edge r x i) := by
  let a := edge r x (r.symm i)
  let b := edge r x i
  let c := x j - x i
  have ht : 0 < det3 N a b := h.turn i
  have ha : 0 ≤ det3 N a c := by
    have hw := h.weak (r.symm i) j
    change 0 ≤ det3 N a (x j - x (r.symm i)) at hw
    have hc : c = (x j - x (r.symm i)) - a := by
      simp only [a, c, edge, Equiv.apply_symm_apply]
      abel
    rw [hc, d_rsub, d_same, sub_zero]
    exact hw
  by_cases hjb : j = r i
  · rw [hjb]
    exact mul_self_pos.mpr (right_ne_zero_of_mul hp.ne)
  have hb : det3 N c b < 0 := by
    rw [d_swap]
    exact neg_neg_of_pos (h.left i j hj hjb)
  change det3 N u a * det3 N u b < 0 at hp
  change 0 < det3 N u c * det3 N u b
  apply pos_of_mul_pos_left _ ht.le
  calc
    _ < (det3 N u a * det3 N u b) * det3 N c b +
        det3 N u b ^ 2 * det3 N a c :=
      add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg hp hb)
        (mul_nonneg (sq_nonneg _) ha)
    _ = (det3 N u c * det3 N u b) * det3 N a b := by
      linear_combination - det3 N u b * d_relation N u a b c

omit [Fintype ι] in
theorem nonextreme (h : LeftPolygon N r x) (u : Vec3)
    (hu : ∀ i, det3 N u (edge r x i) ≠ 0)
    (l k : ι) (hl : ∀ i, det3 N u (x l) ≤ det3 N u (x i))
    (hk : ∀ i, det3 N u (x i) ≤ det3 N u (x k)) (i : ι)
    (hil : i ≠ l) (hik : i ≠ k) :
    0 < det3 N u (edge r x (r.symm i)) * det3 N u (edge r x i) := by
  rcases (mul_ne_zero (hu (r.symm i)) (hu i)).lt_or_gt with hp | hp
  · have h1 := extrema h u i l hil.symm hp
    have h2 := extrema h u i k hik.symm hp
    rw [d_rsub] at h1 h2
    rcases (hu i).lt_or_gt with hi | hi
    · exact False.elim ((not_lt_of_ge
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hk i)) hi.le)) h2)
    · exact False.elim ((not_lt_of_ge
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hl i)) hi.le)) h1)
  · exact hp

/-- Summation by parts in the projected coordinate. -/
theorem square_sum (N u : Vec3) (r : Equiv.Perm ι) (x y : ι → Vec3)
    (hu : ∀ i, det3 N u (edge r x i) ≠ 0)
    (par : ∀ i, ∃ t : ℝ, edge r y i = t • edge r x i) :
    mix N r y y =
      ∑ i, -(det3 N u (y i))^2 * det3 N (edge r x (r.symm i)) (edge r x i) /
        (2 * det3 N u (edge r x (r.symm i)) * det3 N u (edge r x i)) := by
  let H := fun v => det3 N u v
  let e := edge r x
  let c := fun i => det3 N (y i) (e i) / H (e i)
  have hn : ∀ i, H (e i) ≠ 0 := hu
  calc
    _ = ∑ i, (c i * H (y (r i)) / 2 - c i * H (y i) / 2) := by
      apply sum_congr rfl
      intro i _
      obtain ⟨t, ht⟩ := par i
      have hh : H (y (r i)) - H (y i) = t * H (e i) := by
        change det3 N u (y (r i)) - det3 N u (y i) = _
        rw [← d_rsub]
        change det3 N u (edge r y i) = _
        rw [ht, d_rsmul]
      rw [ht, d_rsmul, ← sub_div, ← mul_sub, hh]
      change t * det3 N (y i) (e i) / 2 =
        det3 N (y i) (e i) / H (e i) * (t * H (e i)) / 2
      field_simp [hn i]
    _ = ∑ i, (c (r.symm i) * H (y i) / 2 - c i * H (y i) / 2) := by
      rw [sum_sub_distrib, sum_sub_distrib]
      congr 1
      simpa only [Equiv.symm_apply_apply] using
        Equiv.sum_comp r (fun i => c (r.symm i) * H (y i) / 2)
    _ = _ := by
      apply sum_congr rfl
      intro i _
      have he : det3 N (y (r.symm i)) (e (r.symm i)) = det3 N (y i) (e (r.symm i)) := by
        obtain ⟨t, ht⟩ := par (r.symm i)
        have h0 : det3 N (edge r y (r.symm i)) (e (r.symm i)) = 0 := by
          rw [ht, d_smul, show edge r x (r.symm i) = e (r.symm i) from rfl, d_same, mul_zero]
        rw [edge, Equiv.apply_symm_apply, d_sub] at h0
        exact (sub_eq_zero.mp h0).symm
      dsimp only [c, H, e] at he ⊢
      rw [he]
      field_simp [hu (r.symm i), hu i]
      have hrel := d_relation N u (edge r x (r.symm i)) (edge r x i) (y i)
      rw [d_swap N (edge r x (r.symm i)) (y i)] at hrel
      linear_combination det3 N u (y i) * hrel

theorem width_zero (h : LeftPolygon N r x) (u : Vec3) (y : ι → Vec3)
    (hu : ∀ i, det3 N u (edge r x i) ≠ 0)
    (par : ∀ i, ∃ t : ℝ, edge r y i = t • edge r x i)
    (hw : ∀ i, det3 N u (y i) ≠ 0 →
      0 < det3 N u (edge r x (r.symm i)) * det3 N u (edge r x i)) :
    mix N r y y ≤ 0 ∧ (mix N r y y = 0 → ∀ i, edge r y i = 0) := by
  let F := fun i => -(det3 N u (y i))^2 * det3 N (edge r x (r.symm i)) (edge r x i) /
      (2 * det3 N u (edge r x (r.symm i)) * det3 N u (edge r x i))
  have neg : ∀ i, det3 N u (y i) ≠ 0 → F i < 0 := by
    intro i hi
    unfold F
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hi)) (h.turn i))
      (by rw [mul_assoc]; exact mul_pos (by norm_num) (hw i hi))
  have le : ∀ i ∈ univ, F i ≤ 0 := by
    intro i _
    by_cases hi : det3 N u (y i) = 0
    · simp [F, hi]
    · exact (neg i hi).le
  rw [square_sum N u r x y hu par]
  refine ⟨sum_nonpos le, ?_⟩
  intro hz i
  have hz' := (sum_eq_zero_iff_of_nonpos le).mp hz
  have h0 : ∀ j, det3 N u (y j) = 0 := by
    intro j
    by_contra hj
    exact (neg j hj).ne (hz' j (mem_univ _))
  obtain ⟨t, ht⟩ := par i
  have eh : det3 N u (edge r y i) = 0 := by
    simp only [edge, d_rsub, h0, sub_zero]
  rw [ht, d_rsmul] at eh
  rw [ht, (mul_eq_zero.mp eh).resolve_right (hu i), zero_smul]

/-- Planar mixed area inequality on the kernel of the first variation.
Equality forces all edge velocities to vanish. -/
theorem planar [Nonempty ι] (h : LeftPolygon N r x) (y : ι → Vec3)
    (par : ∀ i, ∃ t : ℝ, edge r y i = t • edge r x i)
    (hm : mix N r x y = 0) :
    mix N r y y ≤ 0 ∧ (mix N r y y = 0 → ∀ i, edge r y i = 0) := by
  obtain ⟨u, hu'⟩ := project h univ
  have hu : ∀ i, det3 N u (edge r x i) ≠ 0 := fun i => hu' i (mem_univ _)
  let H := fun v => det3 N u v
  obtain ⟨l, _, hl'⟩ := exists_min_image univ (fun i => H (x i)) univ_nonempty
  obtain ⟨k, _, hk'⟩ := exists_max_image univ (fun i => H (x i)) univ_nonempty
  have hl := fun i => hl' i (mem_univ _)
  have hk := fun i => hk' i (mem_univ _)
  have hw : H (x k) - H (x l) ≠ 0 := by
    have hu1 := hu l
    rw [edge, d_rsub] at hu1
    change H (x (r l)) - H (x l) ≠ 0 at hu1
    intro he
    exact hu1 (by linarith [hl (r l), hk (r l)])
  let t := (H (y k) - H (y l)) / (H (x k) - H (x l))
  let z := y l - t • x l
  let w := y - t • x - (fun _ => z)
  have hpar : ∀ i, ∃ a : ℝ, edge r w i = a • edge r x i := by
    intro i
    obtain ⟨a, ha⟩ := par i
    refine ⟨a-t, ?_⟩
    have ew : edge r w i = edge r y i - t • edge r x i := by
      simp only [w, edge, Pi.sub_apply, Pi.smul_apply, smul_sub]
      abel
    rw [ew, ha, sub_smul]
  have hsign : ∀ i, det3 N u (w i) ≠ 0 →
      0 < det3 N u (edge r x (r.symm i)) * det3 N u (edge r x i) := by
    intro i hi
    apply nonextreme h u hu l k hl hk i
    · intro he
      exact hi (by simp [he, w, z, d_zero])
    · intro he
      apply hi
      simp only [he, w, z, Pi.sub_apply, Pi.smul_apply, d_rsub, d_rsmul]
      have ht : t * (H (x k) - H (x l)) = H (y k) - H (y l) := div_mul_cancel₀ _ hw
      unfold H at ht
      linarith
  obtain ⟨hle, heq⟩ := width_zero h u w hu hpar hsign
  have hyx : mix N r y x = 0 := by
    rw [← hm]
    apply mix_symm
    intro i
    obtain ⟨a, ha⟩ := par i
    rw [ha, d_smul, d_same, mul_zero]
  have ew : mix N r w w = mix N r y y + t ^ 2 * mix N r x x := by
    simp only [w, mix_sub, mix_const, mix_rsub, mix_rconst, mix_smul, mix_rsmul, hm, hyx]
    ring
  have hx := h.pos
  have ht := mul_nonneg (sq_nonneg t) hx.le
  refine ⟨by linarith, ?_⟩
  intro hy
  have ht0 : t = 0 := by
    by_contra hne
    have := mul_pos (sq_pos_of_ne_zero hne) hx
    linarith
  have hw0 : mix N r w w = 0 := by rw [ew, ht0, hy]; ring
  intro i
  have hi := heq hw0 i
  simpa [edge, w, ht0] using hi

end SphereProof
end
end SteinitzPrism.Mesh

/-! Boundary walks. The lower cap is traversed in reverse. -/
namespace SteinitzPrism.Mesh
noncomputable section
namespace SphereProof

variable {n : ℕ} {P : Planes n}

def deg : Face n → ℕ
  | .inl _ => n
  | .inr _ => 4

def walk : (j : Face n) → Equiv.Perm (Fin (deg j))
  | .inl true => cycle n
  | .inl false => (cycle n).symm
  | .inr _ => cycle 4

def loc : (j : Face n) → Fin (deg j) → Bool × Fin n
  | .inl s, i => (s,i)
  | .inr i, k =>
    if k.val = 0 then (false, prev i) else if k.val = 1 then (false, i)
    else if k.val = 2 then (true,i) else (true,prev i)

def out : (j : Face n) → Fin (deg j) → Face n
  | .inl true, i => side (succ i)
  | .inl false, i => side i
  | .inr i, k =>
    if k.val = 0 then cap false else if k.val = 1 then side (succ i)
    else if k.val = 2 then cap true else side (prev i)

def X (P : Planes n) (j : Face n) (a : Lvl n) (i : Fin (deg j)) : Vec3 :=
  V P a (loc j i).1 (loc j i).2

theorem deg_nonempty (hn : 3 ≤ n) (j : Face n) : Nonempty (Fin (deg j)) := by
  cases j with
  | inl _ => exact ⟨⟨0, show 0 < n by omega⟩⟩
  | inr _ => exact ⟨(0 : Fin 4)⟩

theorem walk_disj (hn : 3 ≤ n) (j : Face n) (k : Fin (deg j)) :
    walk j k ≠ k ∧ walk j k ≠ (walk j).symm k := by
  cases j with
  | inl s =>
    cases s
    · exact ⟨pne hn k, (ssp hn k).symm⟩
    · exact ⟨sne hn k, ssp hn k⟩
  | inr _ => exact ⟨sne (by decide : 3 ≤ 4) k, ssp (by decide : 3 ≤ 4) k⟩

theorem at_face (j : Face n) (k : Fin (deg j)) : incident (loc j k).1 (loc j k).2 j := by
  cases j with
  | inl s => exact Or.inl rfl
  | inr i =>
    change Fin 4 at k
    fin_cases k
    · exact Or.inr (Or.inr (congrArg side (sp i).symm))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (congrArg side (sp i).symm))

theorem at_out (j : Face n) (k : Fin (deg j)) :
    incident (loc j k).1 (loc j k).2 (out j k) ∧
    incident (loc j (walk j k)).1 (loc j (walk j k)).2 (out j k) := by
  cases j with
  | inl s =>
    cases s
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (congrArg side (sp k).symm))⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  | inr i =>
    change Fin 4 at k
    fin_cases k
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩

theorem not_out (hn : 3 ≤ n) (j : Face n) (k l : Fin (deg j)) (h1 : l ≠ k)
    (h2 : l ≠ walk j k) : ¬ incident (loc j l).1 (loc j l).2 (out j k) := by
  cases j with
  | inl s =>
    cases s
    · change l ≠ prev k at h2
      change ¬ incident false l (side k)
      simp only [incident, cap, side, Sum.inr.injEq, reduceCtorEq, false_or, not_or]
      exact ⟨h1.symm, fun he => h2 (by rw [he, ps])⟩
    · change l ≠ succ k at h2
      change ¬ incident true l (side (succ k))
      simp only [incident, cap, side, Sum.inr.injEq, reduceCtorEq, false_or, not_or]
      exact ⟨h2.symm, fun he => h1 ((cycle n).injective he.symm)⟩
  | inr i =>
    change Fin 4 at k l
    change l ≠ cycle 4 k at h2
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | simp [loc, out, incident, cap, side, sp, sne hn i, pne hn i, ssp hn i,
          (ssp hn i).symm]

theorem positive_corner (hp : OpenPrism P) (j : Face n) (k : Fin (deg j)) :
    0 < det3 (P.normal j) (P.normal (out j ((walk j).symm k))) (P.normal (out j k)) := by
  have ht (i : Fin n) : 0 < det3 (P.normal (cap true)) (P.normal (side i))
      (P.normal (side (succ i))) := by simpa using hp.orient true i
  have hb (i : Fin n) : det3 (P.normal (cap false)) (P.normal (side i))
      (P.normal (side (succ i))) < 0 := by simpa using hp.orient false i
  cases j with
  | inl s =>
    cases s
    · change 0 < det3 (P.normal (cap false)) (P.normal (side (succ k))) (P.normal (side k))
      rw [d_swap]
      exact neg_pos.mpr (hb k)
    · change Fin n at k
      change 0 < det3 (P.normal (cap true)) (P.normal (side (succ (prev k))))
        (P.normal (side (succ k)))
      rw [sp]
      exact ht k
  | inr i =>
    change Fin 4 at k
    fin_cases k
    · change 0 < det3 (P.normal (side i)) (P.normal (side (prev i))) (P.normal (cap false))
      rw [← d_rot, d_swap]
      have hh := hb (prev i)
      rw [sp] at hh
      exact neg_pos.mpr hh
    · change 0 < det3 (P.normal (side i)) (P.normal (cap false)) (P.normal (side (succ i)))
      rw [d_rot, d_swap]
      exact neg_pos.mpr (hb i)
    · change 0 < det3 (P.normal (side i)) (P.normal (side (succ i))) (P.normal (cap true))
      rw [← d_rot]
      exact ht i
    · change 0 < det3 (P.normal (side i)) (P.normal (cap true)) (P.normal (side (prev i)))
      rw [d_rot]
      have hh := ht (prev i)
      rw [sp] at hh
      exact hh

theorem X_face (hp : OpenPrism P) (j : Face n) (a : Lvl n) (k : Fin (deg j)) :
    dot3 (P.normal j) (X P j a k) = a j := V_eq hp a _ _ j (at_face j k)

theorem X_add (P : Planes n) (j : Face n) (a b : Lvl n) :
    X P j (a+b) = X P j a + X P j b := by
  funext i
  exact V_add P a b _ _

theorem X_smul (P : Planes n) (j : Face n) (t : ℝ) (a : Lvl n) :
    X P j (t • a) = t • X P j a := by
  funext i
  exact V_smul P t a _ _

theorem X_shift (hp : OpenPrism P) (j : Face n) (z : Vec3) :
    X P j (shift P z) = (fun _ => z) := by
  funext i
  exact V_shift hp z _ _

end SphereProof
end
end SteinitzPrism.Mesh

/-! Face areas as symmetric bilinear forms in the levels. -/
namespace SteinitzPrism.Mesh
noncomputable section
namespace SphereProof
open Finset

variable {n : ℕ} {P : Planes n}

theorem X_edge_normal (hp : OpenPrism P) (j : Face n) (a : Lvl n) (i : Fin (deg j)) :
    dot3 (P.normal j) (edge (walk j) (X P j a) i) = 0 := by
  rw [edge, dot_sub, X_face hp, X_face hp, sub_self]

theorem X_out (hp : OpenPrism P) (j : Face n) (a : Lvl n) (i : Fin (deg j)) :
    dot3 (P.normal (out j i)) (X P j a i) = a (out j i) ∧
    dot3 (P.normal (out j i)) (X P j a (walk j i)) = a (out j i) :=
  ⟨V_eq hp a _ _ _ (at_out j i).1, V_eq hp a _ _ _ (at_out j i).2⟩

theorem X_edge_cross (hp : OpenPrism P) (j : Face n) (a : Lvl n) (i : Fin (deg j)) :
    ∃ t : ℝ, edge (walk j) (X P j a) i = t • cross3 (P.normal j) (P.normal (out j i)) ∧
      (a = P.level → 0 < t) := by
  let b := out j ((walk j).symm i)
  let D := det3 (P.normal b) (P.normal j) (P.normal (out j i))
  let v := edge (walk j) (X P j a) i
  have hd : D < 0 := by
    unfold D b
    rw [d_rot, d_swap]
    exact neg_neg_of_pos (positive_corner hp j i)
  have ho : dot3 (P.normal (out j i)) v = 0 := by
    unfold v
    rw [edge, dot_sub, (X_out hp j a i).2, (X_out hp j a i).1, sub_self]
  refine ⟨D⁻¹ * dot3 (P.normal b) v, ?_, ?_⟩
  · have hv := meet_of_dot (P.normal b) (P.normal j) (P.normal (out j i)) v hd.ne
    have hn : dot3 (P.normal j) v = 0 := X_edge_normal hp j a i
    rw [meet, ho, hn, zero_smul, zero_smul, add_zero, add_zero, smul_smul] at hv
    exact hv.symm
  · intro ha
    apply mul_pos_of_neg_of_neg (inv_lt_zero.mpr hd)
    have hb : dot3 (P.normal b) (X P j a i) = a b := by
      have he := (X_out hp j a ((walk j).symm i)).2
      rw [Equiv.apply_symm_apply] at he
      exact he
    have hi := walk_disj hp.hn j i
    have hno := not_out hp.hn j ((walk j).symm i) (walk j i) hi.2
      (by rw [Equiv.apply_symm_apply]; exact hi.1)
    unfold v
    rw [edge, dot_sub, hb, ha, sub_neg]
    exact hp.strict _ _ _ hno

theorem par_edges (hp : OpenPrism P) (j : Face n) (a : Lvl n) (i : Fin (deg j)) :
    ∃ t : ℝ, edge (walk j) (X P j a) i = t • edge (walk j) (X P j P.level) i := by
  obtain ⟨t, ht, _⟩ := X_edge_cross hp j a i
  obtain ⟨d, hd, hd'⟩ := X_edge_cross hp j P.level i
  exact ⟨t / d, by rw [hd, smul_smul, div_mul_cancel₀ _ (hd' rfl).ne', ht]⟩

theorem left_face (hp : OpenPrism P) (j : Face n) :
    LeftPolygon (P.normal j) (walk j) (X P j P.level) := by
  let x := X P j P.level
  let r := walk j
  have hl : ∀ i l, l ≠ i → l ≠ r i →
      0 < det3 (P.normal j) (edge r x i) (x l - x i) := by
    intro i l h1 h2
    obtain ⟨t, ht, ht'⟩ := X_edge_cross hp j P.level i
    have hn : dot3 (P.normal j) (x l - x i) = 0 := by
      unfold x
      rw [dot_sub, X_face hp, X_face hp, sub_self]
    change 0 < det3 (P.normal j) (edge (walk j) (X P j P.level) i) _
    rw [ht, d_smul, d_cross _ _ _ (hp.unit j) hn]
    apply mul_pos (ht' rfl)
    rw [neg_pos, dot_sub, sub_neg]
    change dot3 _ _ < dot3 _ (X P j P.level i)
    rw [(X_out hp j P.level i).1]
    exact hp.strict _ _ _ (not_out hp.hn j i l h1 h2)
  refine ⟨?_, hl⟩
  intro i
  have hi := walk_disj hp.hn j i
  have hg := hl (r.symm i) (r i) hi.2 (by rw [Equiv.apply_symm_apply]; exact hi.1)
  have hed : x (r i) - x (r.symm i) = edge r x i + edge r x (r.symm i) := by
    simp only [edge, Equiv.apply_symm_apply]
    abel
  rw [hed, d_radd, d_same, add_zero] at hg
  exact hg

def B (P : Planes n) (j : Face n) (a b : Lvl n) : ℝ :=
  mix (P.normal j) (walk j) (X P j a) (X P j b)

theorem B_symm (hp : OpenPrism P) (j : Face n) (a b : Lvl n) :
    B P j a b = B P j b a := by
  apply mix_symm
  intro i
  obtain ⟨t, ht, _⟩ := X_edge_cross hp j a i
  obtain ⟨s, hs, _⟩ := X_edge_cross hp j b i
  rw [ht, hs, d_smul, d_rsmul, d_same, mul_zero, mul_zero]

theorem B_add (P : Planes n) (j : Face n) (a b c : Lvl n) :
    B P j (a+b) c = B P j a c + B P j b c := by
  rw [B, X_add, mix_add]
  rfl

theorem B_smul (P : Planes n) (j : Face n) (t : ℝ) (a b : Lvl n) :
    B P j (t • a) b = t * B P j a b := by
  rw [B, X_smul, mix_smul]
  rfl

theorem B_sub (P : Planes n) (j : Face n) (a b c : Lvl n) :
    B P j (a-b) c = B P j a c - B P j b c := by
  rw [eq_sub_iff_add_eq, ← B_add, sub_add_cancel]

theorem B_shift (hp : OpenPrism P) (j : Face n) (z : Vec3) (a : Lvl n) :
    B P j (shift P z) a = 0 := by
  rw [B, X_shift hp, mix_const]

theorem quad_area (N a b c d : Vec3) :
    det3 N a b / 2 + det3 N b c / 2 + det3 N c d / 2 + det3 N d a / 2 =
    volEdge N (c - a) (d - b) := by
  rw [volEdge, d_sub, d_rsub, d_rsub, d_swap N c b, d_swap N a d]
  ring

theorem B_area (P : Planes n) (a : Lvl n) (j : Face n) :
    B P j a a = area (atLevel P a) j := by
  rw [B, mix_area]
  cases j with
  | inl s =>
    cases s
    · let N := P.normal (cap false)
      let v := V P a false
      change (∑ i, det3 N (v i) (v (prev i)) / 2) = (-1 : ℝ) *
        ∑ i, det3 N (v i) (v (succ i)) / 2
      rw [← Equiv.sum_comp (cycle n) (fun i => det3 N (v i) (v (prev i)) / 2), mul_sum]
      apply sum_congr rfl
      intro i _
      change det3 N (v (succ i)) (v (prev (succ i))) / 2 = _
      rw [ps, d_swap]
      ring
    · simp only [area, ite_true, one_mul]
      rfl
  | inr i =>
    change (∑ k : Fin 4, det3 (P.normal (side i)) (X P (side i) a k)
        (X P (side i) a (cycle 4 k)) / 2) = _
    rw [Fin.sum_univ_four]
    exact quad_area _ (V P a false (prev i)) (V P a false i) (V P a true i)
      (V P a true (prev i))

theorem B_pos (hp : OpenPrism P) (j : Face n) : 0 < B P j P.level P.level := by
  have := deg_nonempty hp.hn j
  exact (left_face hp j).pos

theorem B_rigid (hp : OpenPrism P) (a : Lvl n) (j : Face n) (hm : B P j P.level a = 0) :
    B P j a a ≤ 0 ∧ (B P j a a = 0 → ∀ i, edge (walk j) (X P j a) i = 0) := by
  have := deg_nonempty hp.hn j
  exact planar (left_face hp j) (X P j a) (par_edges hp j a) hm

end SphereProof
end
end SteinitzPrism.Mesh

/-! The polarized support sum. Moving any one of its three level arguments
to the first position leaves it unchanged, by cancellation along edges. -/
namespace SteinitzPrism.Mesh
noncomputable section
namespace SphereProof
open Finset

variable {n : ℕ} {P : Planes n}

theorem closed_walk (f : (Bool × Fin n) → (Bool × Fin n) → ℝ)
    (rev : ∀ (j : Face n) i, f (loc j i) (loc j (walk j i)) +
      f (loc j (walk j i)) (loc j i) = 0) :
    ∑ j : Face n, ∑ i, f (loc j i) (loc j (walk j i)) = 0 := by
  let top := fun i => f (true,i) (true,succ i)
  let bot := fun i => f (false,i) (false,prev i)
  let up := fun i => f (false,i) (true,i)
  let down := fun i => f (true,i) (false,i)
  let lower := fun i => f (false,prev i) (false,i)
  let upper := fun i => f (true,i) (true,prev i)
  have sideSum (i : Fin n) :
      (∑ k, f (loc (side i) k) (loc (side i) (walk (side i) k))) =
      lower i + up i + upper i + down (prev i) := by
    change (∑ k : Fin 4, f (loc (side i) k) (loc (side i) (cycle 4 k))) = _
    rw [Fin.sum_univ_four]
    rfl
  have hbot : ∀ i, lower i + bot i = 0 := fun i => rev (side i) (0 : Fin 4)
  have htop : ∀ i, upper i + top (prev i) = 0 := by
    intro i
    unfold top
    rw [sp]
    exact rev (side i) (2 : Fin 4)
  have hside : ∀ i, up i + down i = 0 := fun i => rev (side i) (1 : Fin 4)
  have st : (∑ i, top (prev i)) = ∑ i, top i := Equiv.sum_comp (cycle n).symm top
  have sd : (∑ i, down (prev i)) = ∑ i, down i := Equiv.sum_comp (cycle n).symm down
  have hs : ∑ i, (lower i + up i + upper i + down (prev i)) =
      (∑ i, lower i) + (∑ i, up i) + (∑ i, upper i) + ∑ i, down i := by
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sd]
  have hz : ∑ i, (lower i + bot i + (upper i + top (prev i)) + (up i + down i)) = 0 := by
    simp only [hbot, htop, hside, add_zero, sum_const_zero]
  simp only [sum_add_distrib, st] at hz
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  change (∑ i, top i) + (∑ i, bot i) +
    (∑ i, ∑ k, f (loc (side i) k) (loc (side i) (walk (side i) k))) = 0
  simp only [sideSum]
  rw [hs]
  linarith

def flux (P : Planes n) (a b c : Lvl n) (i k : Bool × Fin n) : ℝ :=
  det3 (V P a i.1 i.2) (V P b i.1 i.2) (V P c k.1 k.2 - V P c i.1 i.2) / 2

theorem slide (x y e : Vec3) (t s u : ℝ) :
    det3 (x + t • e) (y + s • e) (u • e) = det3 x y (u • e) := by
  rw [d_rsmul, d_rsmul, d_add, d_smul, d_same, mul_zero, add_zero,
    d_rot (x + t • e), d_radd, d_rsmul, d_same, mul_zero, add_zero, ← d_rot]

theorem flux_rev (hp : OpenPrism P) (a b c : Lvl n) (j : Face n) (i : Fin (deg j)) :
    flux P a b c (loc j i) (loc j (walk j i)) +
      flux P a b c (loc j (walk j i)) (loc j i) = 0 := by
  let r := walk j
  let e := edge r (X P j P.level) i
  obtain ⟨t, ht⟩ := par_edges hp j a i
  obtain ⟨s, hs⟩ := par_edges hp j b i
  obtain ⟨u, hu⟩ := par_edges hp j c i
  have ha : X P j a (r i) = X P j a i + t • e :=
    (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)
  have hb : X P j b (r i) = X P j b i + s • e :=
    (sub_eq_iff_eq_add.mp hs).trans (add_comm _ _)
  have hc : X P j c (r i) - X P j c i = u • e := hu
  change det3 (X P j a i) (X P j b i) (X P j c (r i) - X P j c i) / 2 +
    det3 (X P j a (r i)) (X P j b (r i)) (X P j c i - X P j c (r i)) / 2 = 0
  rw [ha, hb, hc, ← neg_sub (X P j c (r i)) (X P j c i), hc, ← neg_smul, slide,
    d_rsmul, d_rsmul]
  ring

def T (P : Planes n) (a b c : Lvl n) : ℝ := ∑ j, a j * B P j b c

theorem T_bc (hp : OpenPrism P) (a b c : Lvl n) :
    T P a b c = T P a c b := by
  unfold T
  exact sum_congr rfl fun i _ => by rw [B_symm hp i b c]

theorem T_ab (hp : OpenPrism P) (a b c : Lvl n) :
    T P a b c = T P b a c := by
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (closed_walk (flux P a b c) (flux_rev hp a b c))
  unfold T
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold B mix
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have he := normal_det (P.normal j) (X P j a i) (X P j b i)
    (edge (walk j) (X P j c) i) (hp.unit j) (X_edge_normal hp j c i)
  rw [X_face hp, X_face hp] at he
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, he]
  rfl

theorem T_add (P : Planes n) (a b c d : Lvl n) :
    T P (a+b) c d = T P a c d + T P b c d := by
  simp only [T, Pi.add_apply, add_mul, sum_add_distrib]

theorem T_smul (P : Planes n) (t : ℝ) (a b c : Lvl n) :
    T P (t • a) b c = t * T P a b c := by
  simp only [T, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

theorem T_sub (P : Planes n) (a b c d : Lvl n) :
    T P (a-b) c d = T P a c d - T P b c d := by
  rw [eq_sub_iff_add_eq, ← T_add, sub_add_cancel]

theorem T_shift (hp : OpenPrism P) (z : Vec3) (a b : Lvl n) :
    T P (shift P z) a b = 0 := by
  rw [T_ab hp, T]
  simp [B_shift hp]

theorem support (P : Planes n) (a : Lvl n) :
    T P 1 a a = surface (atLevel P a) := by
  simp only [T, B_area, Pi.one_apply, one_mul, surface]

theorem vol (P : Planes n) (a : Lvl n) :
    T P a a a / 3 = volume (atLevel P a) := by
  simp only [T, B_area, volume, atLevel]

end SphereProof
end
end SteinitzPrism.Mesh

/-! Positive support weights and rigidity of the common area differential. -/
namespace SteinitzPrism.Mesh
noncomputable section
namespace SphereProof
open Finset
variable {n : ℕ} {P : Planes n}

theorem interior (hp : OpenPrism P) : ∃ z : Vec3, ∀ j, 0 < (P.level - shift P z) j := by
  let p : Bool × Fin n → Vec3 := fun k => vertex P k.1 k.2
  have hn := hp.hn
  let i₀ : Fin n := ⟨0, by omega⟩
  have : Nonempty (Bool × Fin n) := ⟨(true, i₀)⟩
  let m : ℝ := Fintype.card (Bool × Fin n)
  have hm : 0 < m := by
    unfold m
    exact_mod_cast (Fintype.card_pos (α := Bool × Fin n))
  refine ⟨m⁻¹ • (∑ k, p k), ?_⟩
  intro j
  have hle (k : Bool × Fin n) : dot3 (P.normal j) (p k) ≤ P.level j := by
    by_cases hj : incident k.1 k.2 j
    · exact (V_eq hp P.level _ _ j hj).le
    · exact (hp.strict _ _ j hj).le
  have hex : ∃ k : Bool × Fin n, ¬ incident k.1 k.2 j := by
    cases j with
    | inl s => exact ⟨(!s,i₀), by cases s <;> simp [incident, cap, side]⟩
    | inr i =>
      refine ⟨(true, succ i), ?_⟩
      change ¬ incident true (succ i) (side i)
      simp only [incident, cap, side, reduceCtorEq, Sum.inr.injEq, false_or, not_or]
      exact ⟨(sne hn i).symm, fun he => ssp hn i ((congrArg prev he).trans (ps _)).symm⟩
  obtain ⟨k, hk⟩ := hex
  have hs : (∑ k, dot3 (P.normal j) (p k)) < ∑ _ : Bool × Fin n, P.level j :=
    sum_lt_sum (fun i _ => hle i) ⟨k, mem_univ k, hp.strict _ _ j hk⟩
  rw [sum_const, card_univ, nsmul_eq_mul] at hs
  change 0 < P.level j - dot3 (P.normal j) (m⁻¹ • (∑ k, p k))
  rw [sub_pos, dot_smul, dot_sum, inv_mul_lt_iff₀ hm]
  exact hs

theorem surface_pos (hp : OpenPrism P) : 0 < T P 1 P.level P.level := by
  unfold T
  exact sum_pos (fun j _ => by simpa only [Pi.one_apply, one_mul] using B_pos hp j)
    ⟨cap true, mem_univ _⟩

theorem volume_pos (hp : OpenPrism P) : 0 < T P P.level P.level P.level := by
  obtain ⟨z, hz⟩ := interior hp
  have h : 0 < T P (P.level - shift P z) P.level P.level :=
    sum_pos (fun j _ => mul_pos (hz j) (B_pos hp j)) ⟨cap true, mem_univ _⟩
  rwa [T_sub, T_shift hp, sub_zero] at h

theorem cycle_constant {α : Type} (f : Fin n → α) (h : ∀ i, f (succ i) = f i)
    (hn : 0 < n) (i : Fin n) : f i = f ⟨0,hn⟩ := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    let j : Fin n := ⟨i, by omega⟩
    have he : (⟨i+1, hi⟩ : Fin n) = succ j := Fin.ext (Nat.mod_eq_of_lt hi).symm
    rw [he, h]
    exact ih j.isLt

theorem edges_rigid (hp : OpenPrism P) (d : Lvl n)
    (he : ∀ j i, edge (walk j) (X P j d) i = 0) :
    ∃ z : Vec3, d = shift P z := by
  have hn := hp.hn
  have hn0 : 0 < n := by omega
  let k : Fin n := ⟨0, hn0⟩
  let z := V P d true k
  have hw (i : Fin n) : V P d true (succ i) = V P d true i :=
    sub_eq_zero.mp (he (cap true) i)
  have ht (i : Fin n) : V P d true i = z := cycle_constant _ hw hn0 i
  have hb (i : Fin n) : V P d false i = z := by
    have hi : V P d true i - V P d false i = 0 := he (side i) (1 : Fin 4)
    exact (sub_eq_zero.mp hi).symm.trans (ht i)
  refine ⟨z, ?_⟩
  funext j
  change d j = dot3 (P.normal j) z
  cases j with
  | inl s =>
    have hv : V P d s k = z := by cases s; exact hb k; exact ht k
    rw [← hv]
    exact (V_eq hp d s k _ (Or.inl rfl)).symm
  | inr i =>
    rw [← ht i]
    exact (V_eq hp d true i _ (Or.inr (Or.inl rfl))).symm

/-- Only translations annihilate every face area differential. -/
theorem rigid (hp : OpenPrism P) (d : Lvl n) (h : ∀ j, B P j P.level d = 0) :
    ∃ z : Vec3, d = shift P z := by
  obtain ⟨z, hz⟩ := interior hp
  have he : T P (P.level - shift P z) d d = 0 := by
    rw [T_sub, T_shift hp, sub_zero, T_ab hp, T]
    simp only [h, mul_zero, sum_const_zero]
  have hn (j : Face n) (_ : j ∈ univ) : (P.level - shift P z) j * B P j d d ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hz j).le (B_rigid hp d j (h j)).1
  apply edges_rigid hp
  intro j
  have heq := (sum_eq_zero_iff_of_nonpos hn).mp he j (mem_univ _)
  exact (B_rigid hp d j (h j)).2 ((mul_eq_zero.mp heq).resolve_left (hz j).ne')

end SphereProof
end
end SteinitzPrism.Mesh

/-! The first variation at a minimum, using only a neighborhood of the
given levels. -/
namespace SteinitzPrism.Mesh
noncomputable section
namespace SphereProof
open Finset Filter Topology
variable {n : ℕ} {P : Planes n}

theorem nearby (hp : OpenPrism P) (k : Lvl n) :
    ∀ᶠ t : ℝ in 𝓝 0, OpenPrism (atLevel P (P.level + t • k)) := by
  have hs : ∀ᶠ t : ℝ in 𝓝 0, ∀ s i j, ¬ incident s i j →
      dot3 (P.normal j) (V P (P.level + t • k) s i) < (P.level + t • k) j := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hi : incident s i j
    · exact Eventually.of_forall (fun _ h => (h hi).elim)
    let f := fun t : ℝ => dot3 (P.normal j) (V P P.level s i) +
      t * dot3 (P.normal j) (V P k s i)
    let g := fun t : ℝ => P.level j + t * k j
    have hf : ContinuousAt f 0 := continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hg : ContinuousAt g 0 := continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have h0 : f 0 < g 0 := by
      simp only [f, g, zero_mul, add_zero]
      exact hp.strict s i j hi
    filter_upwards [hf.eventually_lt hg h0] with t ht
    intro _
    rw [V_add, V_smul, dot_add, dot_smul]
    exact ht
  filter_upwards [hs] with t ht
  exact ⟨hp.hn, hp.unit, hp.orient, ht⟩

theorem T_line (hp : OpenPrism P) (a h k : Lvl n) (t : ℝ) :
    T P a (h+t • k) (h+t • k) = T P a h h + t * (2 * T P a h k + t * T P a k k) := by
  have step (b c : Lvl n) : T P b (h+t • k) c = T P b h c + t * T P b k c := by
    rw [T_ab hp, T_add, T_smul, T_ab hp h, T_ab hp k]
  rw [step, T_bc hp a h, step, T_bc hp a k (h+t • k), step, T_bc hp a k h]
  ring

theorem T_line_deriv (hp : OpenPrism P) (a h k : Lvl n) :
    HasDerivAt (fun t : ℝ => T P a (h+t • k) (h+t • k)) (2 * T P a h k) 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have hd := (hasDerivAt_const (0 : ℝ) (T P a h h)).add
    (ht.mul ((hasDerivAt_const (0 : ℝ) (2 * T P a h k)).add (ht.mul_const (T P a k k))))
  simp only [T_line hp]
  simpa only [Pi.add_apply, zero_mul, one_mul, add_zero, zero_add] using! hd

theorem T_cube_deriv (hp : OpenPrism P) (h k : Lvl n) :
    HasDerivAt (fun t : ℝ => T P (h+t • k) (h+t • k) (h+t • k)) (3 * T P k h h) 0 := by
  have hd := (T_line_deriv hp h h k).add ((hasDerivAt_id' (0 : ℝ)).mul (T_line_deriv hp k h k))
  have h1 : T P h h k = T P k h h := by rw [T_bc hp, T_ab hp]
  have h2 : 2 * T P h h k + (1 * T P k (h + (0 : ℝ) • k) (h + (0 : ℝ) • k) +
      0 * (2 * T P k h k)) = 3 * T P k h h := by
    rw [h1, zero_smul, add_zero]
    ring
  rw [← h2]
  simp only [T_add, T_smul]
  exact hd

theorem ratio_stationary {f g : ℝ → ℝ} {u v : ℝ}
    (hf : HasDerivAt f (2*u) 0) (hg : HasDerivAt g (3*v) 0)
    (hf0 : 0 < f 0) (hg0 : 0 < g 0)
    (hm : IsLocalMin (fun t => (f t)^3 / (g t / 3)^2) 0) :
    g 0 * u = f 0 * v := by
  have hne : (g 0 / 3)^2 ≠ 0 := by positivity
  have hd := hm.hasDerivAt_eq_zero ((hf.pow 3).div ((hg.div_const 3).pow 2) hne)
  have he := (div_eq_zero_iff.mp hd).resolve_right (pow_ne_zero 2 hne)
  norm_num [Pi.pow_apply] at he
  apply mul_left_cancel₀ (show 2 * (f 0)^2 * g 0 / 3 ≠ 0 by positivity)
  linear_combination he

theorem stationarity (hp : Minimum P) (k : Lvl n) :
    T P P.level P.level P.level * T P 1 P.level k =
      T P 1 P.level P.level * T P k P.level P.level := by
  let l := fun t : ℝ => P.level + t • k
  let f := fun t => T P 1 (l t) (l t)
  let g := fun t => T P (l t) (l t) (l t)
  have h0 : l 0 = P.level := by simp [l]
  have hf0 : f 0 = T P 1 P.level P.level := by unfold f; rw [h0]
  have hg0 : g 0 = T P P.level P.level P.level := by unfold g; rw [h0]
  have hm : IsLocalMin (fun t => (f t)^3 / (g t / 3)^2) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), (f 0)^3 / (g 0 / 3)^2 ≤ (f t)^3 / (g t / 3)^2
    filter_upwards [nearby hp.1 k] with t ht
    unfold f g
    rw [h0, support, vol, support, vol]
    exact hp.2 _ ht
  have he := ratio_stationary (f := f) (g := g) (T_line_deriv hp.1 1 P.level k)
    (T_cube_deriv hp.1 P.level k) (by rw [hf0]; exact surface_pos hp.1)
    (by rw [hg0]; exact volume_pos hp.1) hm
  rwa [hf0, hg0] at he

theorem differential (hp : Minimum P) (j : Face n) :
    B P j P.level (T P P.level P.level P.level • (1 : Lvl n) -
      T P 1 P.level P.level • P.level) = 0 := by
  let k : Lvl n := fun i => if i = j then 1 else 0
  have h := stationarity hp k
  rw [T_bc hp.1 1 P.level k, T_ab hp.1 1 k P.level] at h
  have hk (b c : Lvl n) : T P k b c = B P j b c := by
    simp [T, k]
  rw [hk, hk] at h
  rw [B_symm hp.1, B_sub, B_smul, B_smul, sub_eq_zero]
  exact h

end SphereProof
end
end SteinitzPrism.Mesh

/-! Recover the unit levels by a positive homothety and a translation. -/
namespace SteinitzPrism.Mesh
noncomputable section
namespace SphereProof
variable {n : ℕ} {P : Planes n}

theorem moved_open (hp : OpenPrism P) {t : ℝ} (ht : 0 < t) (z : Vec3) :
    OpenPrism (atLevel P (t • P.level + shift P z)) := by
  refine ⟨hp.hn, hp.unit, hp.orient, ?_⟩
  intro s i j hj
  change dot3 (P.normal j) (V P (t • P.level + shift P z) s i) <
    t * P.level j + dot3 (P.normal j) z
  rw [V_add, V_smul, V_shift hp, dot_add, dot_smul]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hp.strict s i j hj) ht) le_rfl

theorem moved_T (hp : OpenPrism P) (t : ℝ) (z : Vec3) (a b : Lvl n) :
    T P (t • P.level + shift P z) a b = t * T P P.level a b := by
  rw [T_add, T_smul, T_shift hp, add_zero]

theorem moved_pair (hp : OpenPrism P) (t : ℝ) (z : Vec3) (a : Lvl n) :
    T P a (t • P.level + shift P z) (t • P.level + shift P z) =
      t^2 * T P a P.level P.level := by
  rw [T_ab hp, moved_T hp, T_bc hp, T_ab hp P.level (t • P.level + shift P z),
    moved_T hp, T_bc hp P.level P.level a, T_ab hp P.level a, sq, mul_assoc]

theorem moved_quotient (hp : OpenPrism P) {t : ℝ} (ht : 0 < t) (z : Vec3) :
    quotient (atLevel P (t • P.level + shift P z)) = quotient P := by
  let a := t • P.level + shift P z
  have hs : surface (atLevel P a) = t^2 * surface P := by
    rw [← support, moved_pair hp, support]
    rfl
  have hv : volume (atLevel P a) = t^3 * volume P := by
    rw [← vol, moved_T hp, moved_pair hp]
    change t * (t^2 * T P P.level P.level P.level) / 3 =
      t^3 * volume (atLevel P P.level)
    rw [← vol]
    ring
  change quotient (atLevel P a) = _
  rw [quotient, hs, hv, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 6 ht.ne')

theorem normalize (hp : Minimum P) {W S : ℝ} (hW : 0 < W) (hS : 0 < S)
    (z : Vec3) (hd : W • (1 : Lvl n) - S • P.level = shift P z) :
    ∃ Q : Planes n, Minimum Q ∧ Tangent Q := by
  let t := S / W
  let w := W⁻¹ • z
  have ht : 0 < t := div_pos hS hW
  refine ⟨atLevel P (t • P.level + shift P w), ⟨moved_open hp.1 ht w, ?_⟩, ?_⟩
  · intro R hR
    rw [moved_quotient hp.1 ht w]
    exact hp.2 R hR
  · intro j
    have he := congrFun hd j
    change W * 1 - S * P.level j = dot3 (P.normal j) z at he
    change S / W * P.level j + dot3 (P.normal j) (W⁻¹ • z) = 1
    rw [dot_smul, ← he]
    field_simp
    ring

end SphereProof

open SphereProof in
/-- A minimum in the open raw prism type admits a unit-tangent minimum. -/
theorem insphere {n : ℕ} (_hn : 6 ≤ n) (P : Planes n) (h : Minimum P) :
    ∃ Q : Planes n, Minimum Q ∧ Tangent Q := by
  obtain ⟨z, hz⟩ := rigid h.1 _ (differential h)
  exact normalize h (volume_pos h.1) (surface_pos h.1) z hz

end
end SteinitzPrism.Mesh
