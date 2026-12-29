module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Balanced Kronecker substitution. The proof is independent of the
number of variables and of the source of the integer coefficients. -/
namespace SteinitzPrism.Packing
noncomputable section

variable {α : Type}

def valZ (L : List α) (c : α → ℤ) : ℤ := (L.map c).sum
def valR (L : List α) (c : α → ℝ) : ℝ := (L.map c).sum

lemma integral_bound (L : List α) (c d : α → ℤ) (h : ∀ i ∈ L, |c i| ≤ d i) :
    |valZ L c| ≤ valZ L d := by
  induction L with
  | nil => simp [valZ]
  | cons a L ih =>
    simp only [valZ,List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi]))))

private lemma split_Z (L : List α) (c : α → ℤ) (k : α → ℕ) (b : ℤ) :
    valZ L (fun i => c i*b^k i) =
    valZ L (fun i => if k i = 0 then c i else 0) +
    b * valZ L (fun i => (if k i = 0 then 0 else c i)*b^(k i-1)) := by
  induction L with
  | nil => simp [valZ]
  | cons a L ih =>
    simp only [valZ,List.map_cons,List.sum_cons] at *
    rw [ih]
    cases hv : k a with
    | zero => simp [add_assoc]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, pow_succ]
      ring

private lemma split_R (L : List α) (c : α → ℤ) (k : α → ℕ) (w : ℕ → ℝ) :
    valR L (fun i => (c i : ℝ)*w (k i)) =
    (valZ L (fun i => if k i = 0 then c i else 0) : ℝ)*w 0 +
    valR L (fun i => ((if k i = 0 then 0 else c i : ℤ) : ℝ)*w ((k i-1)+1)) := by
  induction L with
  | nil => simp [valR,valZ]
  | cons a L ih =>
    simp only [valR,valZ,List.map_cons,List.sum_cons,Int.cast_add] at *
    rw [ih]
    cases hv : k a with
    | zero => simp; ring
    | succ n => simp; ring

theorem balanced (L : List α) (b : ℤ) (n : ℕ) (c : α → ℤ) (k : α → ℕ) (w : ℕ → ℝ)
    (hsize : ∀ i ∈ L, k i ≤ n)
    (hbound : valZ L (fun i => |c i|) < b)
    (hzero : valZ L (fun i => c i * b^k i) = 0) :
    valR L (fun i => (c i : ℝ)*w (k i)) = 0 := by
  induction n generalizing c k w with
  | zero =>
    have aux : ∀ xs : List α, (∀ i ∈ xs, k i ≤ 0) →
        valR xs (fun i => (c i : ℝ)*w (k i)) =
          (valZ xs (fun i => c i*b^k i) : ℝ)*w 0 := by
      intro xs hh
      induction xs with
      | nil => simp [valZ,valR]
      | cons a l ih =>
        have h := ih (fun i hi => hh i (by simp [hi]))
        have h1 : k a = 0 := Nat.eq_zero_of_le_zero (hh a (by simp))
        simp only [valR,valZ,List.map_cons,List.sum_cons,Int.cast_add] at h ⊢
        rw [h,h1,pow_zero,mul_one,add_mul]
    rw [aux L hsize,hzero,Int.cast_zero,zero_mul]
  | succ n ih =>
    have hb : 0 < b := lt_of_le_of_lt ((abs_nonneg _).trans
      (integral_bound L c (fun i => |c i|) (fun _ _ => le_rfl))) hbound
    let c₀ := fun i => if k i = 0 then c i else 0
    let c₁ := fun i => if k i = 0 then 0 else c i
    have hsmall : |valZ L c₀| < b := by
      apply lt_of_le_of_lt _ hbound
      apply integral_bound
      intro i _
      unfold c₀
      split <;> simp
    rw [split_Z] at hzero
    change valZ L c₀ + b * valZ L (fun i => c₁ i*b^(k i-1)) = 0 at hzero
    have hd : b ∣ valZ L c₀ :=
      ⟨-valZ L (fun i => c₁ i*b^(k i-1)),by rw [mul_neg]; linarith only [hzero]⟩
    have he : valZ L c₀ = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (by rw [abs_lt] at hsmall; omega)
    rw [he,zero_add] at hzero
    rw [split_R,he,Int.cast_zero,zero_mul,zero_add]
    apply ih c₁ (fun i => k i-1) (fun j => w (j+1)) _ _ (mul_eq_zero.mp hzero |>.resolve_left hb.ne')
    · exact fun i hi => Nat.sub_le_iff_le_add.mpr (hsize i hi)
    · apply lt_of_le_of_lt _ hbound
      unfold valZ
      apply List.sum_le_sum
      intro i _
      unfold c₁
      split <;> simp

end
end SteinitzPrism.Packing
