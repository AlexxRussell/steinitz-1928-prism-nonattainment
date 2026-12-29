module

public import PrismProofs.SteinitzPrism.MeshData

@[expose] public section

/-! A finite proof of the centroid triangle bound. With the two chosen edge
endpoints as fan origins, the difference of their triangle areas is an
increment of the height above the chosen edge, scaled in area units. -/
namespace SteinitzPrism.Mesh.Fan
open Finset
noncomputable section
variable {n : ℕ}

theorem path_bound (A d : ℕ → ℝ) (k : ℕ) (hz : d 0 = 0)
    (ha : ∀ j < k, 0 ≤ A j) (hd : ∀ j < k, d (j+1) ≤ d j + A j) :
    d k ≤ ∑ j ∈ range k, A j ∧
    ∑ j ∈ range k, A j * (d j + d (j+1)) ≤ (∑ j ∈ range k, A j)^2 := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih (fun j hj => ha j (Nat.lt_succ_of_lt hj))
      (fun j hj => hd j (Nat.lt_succ_of_lt hj))
    have h3 := hd k (Nat.lt_succ_self k)
    have h4 : d k + d (k+1) ≤ 2 * (∑ j ∈ range k, A j) + A k := by
      linarith only [h1,h3]
    simp only [sum_range_succ]
    exact ⟨by linarith only [h1,h3], by
      linarith only [h2,mul_le_mul_of_nonneg_left h4 (ha k (Nat.lt_succ_self k))]⟩

def step (r : Fin n) (k : ℕ) : Fin n :=
  ⟨(r.val + k) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩

theorem step_start (r : Fin n) : step r 0 = r := by
  apply Fin.ext
  change (r.val + 0) % n = r.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt r.isLt]

theorem step_next (r : Fin n) (k : ℕ) : step r (k+1) = succ (step r k) := by
  apply Fin.ext
  change (r.val + (k + 1)) % n = ((r.val+k)%n + 1) % n
  rw [← Nat.add_assoc, Nat.mod_add_mod]

theorem step_inj (r : Fin n) : Function.Injective (fun i : Fin n => step r i.val) := by
  intro i j hij
  have he : (r.val + i.val) % n = (r.val + j.val) % n := congrArg Fin.val hij
  have reduce (a : Fin n) (h : ¬ r.val + a.val < n) :
      (r.val + a.val) % n = r.val + a.val - n := by
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ r.val + a.val), Nat.mod_eq_of_lt (by omega)]
  apply Fin.ext
  by_cases hi : r.val + i.val < n
  · rw [Nat.mod_eq_of_lt hi] at he
    by_cases hj : r.val + j.val < n
    · rw [Nat.mod_eq_of_lt hj] at he
      omega
    · rw [reduce j hj] at he
      omega
  · rw [reduce i hi] at he
    by_cases hj : r.val + j.val < n
    · rw [Nat.mod_eq_of_lt hj] at he
      omega
    · rw [reduce j hj] at he
      omega

theorem step_sum (r : Fin n) (f : Fin n → ℝ) :
    (∑ j ∈ range n, f (step r j)) = ∑ i, f i := by
  refine sum_bij (fun j _ => step r j) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro j hj k hk he
    exact congrArg Fin.val (@step_inj n r ⟨j,mem_range.mp hj⟩
      ⟨k,mem_range.mp hk⟩ he)
  · intro i _
    obtain ⟨j,hj⟩ := ((Finite.injective_iff_bijective).mp (step_inj r)).2 i
    exact ⟨j.val,mem_range.mpr j.isLt,hj⟩

theorem cyclic_bound (r : Fin n) (A d : Fin n → ℝ) (hz : d r = 0)
    (ha : ∀ i, 0 ≤ A i) (hd : ∀ i, d (succ i) ≤ d i + A i) :
    ∑ i, A i * (d i + d (succ i)) ≤ (∑ i, A i)^2 := by
  have h := (path_bound (fun j => A (step r j)) (fun j => d (step r j)) n
    (by rw [step_start,hz]) (fun j _ => ha _) (fun j _ => by rw [step_next]; exact hd _)).2
  simp only [step_next] at h
  rw [← step_sum r (fun i => A i * (d i + d (succ i))), ← step_sum r A]
  exact h

theorem permute (r : Fin n) (f : Fin n → ℝ) : ∑ i, f (succ i) = ∑ i, f i := by
  rw [← step_sum r (fun i => f (succ i)), ← step_sum r f]
  simp only [← step_next]
  have h : step r n = step r 0 := by
    apply Fin.ext
    change (r.val + n) % n = (r.val + 0) % n
    rw [Nat.add_mod_right,Nat.add_zero]
  have hs := sum_range_succ' (fun j => f (step r j)) n
  rw [sum_range_succ,h] at hs
  exact (add_right_cancel hs).symm

end
end SteinitzPrism.Mesh.Fan
