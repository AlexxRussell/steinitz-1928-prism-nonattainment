module

public import PrismProofs.SteinitzPrism.MeshData

@[expose] public section

/-! Incidence, orientation and slack for the two rows of corners. -/
namespace SteinitzPrism.Mesh.Basic
noncomputable section
variable {n : ℕ} {P : Planes n}

theorem next_val (i : Fin n) : (succ i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  change (i.val + 1) % n = _
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val + 1 = n by omega, Nat.mod_self]

theorem prev_val (i : Fin n) : (prev i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  change (i.val + n - 1) % n = _
  split
  · rw [show i.val = 0 by assumption, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show i.val + n - 1 = i.val - 1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

theorem next_prev (i : Fin n) : succ (prev i) = i := by
  apply Fin.ext
  rw [next_val,prev_val]
  split_ifs <;> omega

theorem prev_next (i : Fin n) : prev (succ i) = i := by
  have hl : Function.LeftInverse (@succ n) prev := next_prev
  obtain ⟨a,ha⟩ := ((Finite.injective_iff_bijective).mp hl.injective).2 i
  rw [← ha,next_prev]

theorem next_ne (hn : 2 ≤ n) (i : Fin n) : succ i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [next_val] at hv
  split at hv <;> omega

theorem prev_ne (hn : 2 ≤ n) (i : Fin n) : prev i ≠ i := by
  intro h
  have hh := next_prev i
  rw [h] at hh
  exact next_ne hn i hh

theorem next_next_ne (hn : 3 ≤ n) (i : Fin n) : succ (succ i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [next_val,next_val] at hv
  split_ifs at hv <;> omega

theorem dot_sub (v a b : Vec3) : dot3 v (a - b) = dot3 v a - dot3 v b := by
  simp only [dot3, Prod.fst_sub, Prod.snd_sub]
  ring

theorem dot_add (v a b : Vec3) : dot3 v (a + b) = dot3 v a + dot3 v b := by
  simp only [dot3, Prod.fst_add, Prod.snd_add]
  ring

theorem dot_scale (v a : Vec3) (t : ℝ) : dot3 v (t • a) = t * dot3 v a := by
  simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem dot_zero (v : Vec3) : dot3 v 0 = 0 := by simp [dot3]
theorem dot_symm (u v : Vec3) : dot3 u v = dot3 v u := by unfold dot3; ring

theorem triple (a b c : Vec3) (x y z : ℝ) (hd : det3 a b c ≠ 0) :
    dot3 a (meet a b c x y z) = x ∧ dot3 b (meet a b c x y z) = y ∧
      dot3 c (meet a b c x y z) = z := by
  have expand (v : Vec3) :
      dot3 v (meet a b c x y z) = (det3 a b c)⁻¹ *
      (x * det3 v b c + y * det3 v c a + z * det3 v a b) := by
    simp only [meet,dot_scale,dot_add,det3]
  have cyc (u v w : Vec3) : det3 v w u = det3 u v w := by unfold det3 dot3 cross3; ring
  have dbl (u v : Vec3) : det3 u u v = 0 := by unfold det3 dot3 cross3; ring
  have rev (u v : Vec3) : det3 u v u = 0 := by unfold det3 dot3 cross3; ring
  simp only [expand, dbl, rev, cyc a b c,
    mul_zero,add_zero,zero_add]
  constructor
  · field_simp
  constructor
  · field_simp
  · rw [cyc b c a,cyc a b c]
    field_simp

def spin (s : Bool) : ℝ := if s then 1 else -1

theorem independent (h : OpenPrism P) (s : Bool) (i : Fin n) :
    det3 (P.normal (cap s)) (P.normal (side i)) (P.normal (side (succ i))) ≠ 0 := by
  intro he
  have hv := h.orient s i
  rw [he,mul_zero] at hv
  exact lt_irrefl _ hv

theorem on_three (h : OpenPrism P) (s : Bool) (i : Fin n) :
    dot3 (P.normal (cap s)) (vertex P s i) = P.level (cap s) ∧
    dot3 (P.normal (side i)) (vertex P s i) = P.level (side i) ∧
    dot3 (P.normal (side (succ i))) (vertex P s i) = P.level (side (succ i)) :=
  triple _ _ _ _ _ _ (independent h s i)

theorem at_face (h : OpenPrism P) (s : Bool) (i : Fin n) (j : Face n) (hj : incident s i j) :
    dot3 (P.normal j) (vertex P s i) = P.level j := by
  rcases hj with rfl | rfl | rfl
  · exact (on_three h s i).1
  · exact (on_three h s i).2.1
  · exact (on_three h s i).2.2

theorem admissible (h : OpenPrism P) (s : Bool) (i : Fin n) (j : Face n) :
    dot3 (P.normal j) (vertex P s i) ≤ P.level j := by
  by_cases hj : incident s i j
  · exact le_of_eq (at_face h s i j hj)
  · exact le_of_lt (h.strict s i j hj)

theorem forward (h : OpenPrism P) (s : Bool) (i : Fin n) :
    dot3 (P.normal (side i)) (vertex P s (succ i)) < P.level (side i) := by
  apply h.strict
  simp only [incident,side,cap,Sum.inr.injEq,reduceCtorEq,false_or]
  exact not_or.mpr ⟨(next_ne (by have := h.hn; omega) i).symm,(next_next_ne h.hn i).symm⟩

theorem backward (h : OpenPrism P) (s : Bool) (i : Fin n) :
    dot3 (P.normal (side (succ i))) (vertex P s (prev i)) < P.level (side (succ i)) := by
  apply h.strict
  simp only [incident,side,cap,Sum.inr.injEq,reduceCtorEq,false_or,next_prev]
  exact not_or.mpr ⟨fun he => next_next_ne h.hn i ((congrArg succ he).trans (next_prev i)),
    next_ne (by have := h.hn; omega) i⟩

theorem opposite (h : OpenPrism P) (s : Bool) (i : Fin n) :
    dot3 (P.normal (cap (!s))) (vertex P s i) < P.level (cap (!s)) := by
  apply h.strict
  cases s <;> simp [incident,side,cap]

end
end SteinitzPrism.Mesh.Basic
