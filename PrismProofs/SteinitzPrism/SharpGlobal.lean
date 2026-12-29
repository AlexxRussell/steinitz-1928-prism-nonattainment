module

public import PrismProofs.SteinitzPrism.SharpLocal
public import PrismProofs.SteinitzPrism.SharpCycle
public import PrismProofs.SteinitzPrism.StationaryBound

@[expose] public section

/-! The two local certificates use a common angle box and common control
data. The six-sided comparison uses the exact volume of the symmetric competitor. -/
namespace SteinitzPrism
open Finset
noncomputable section

theorem sharp_comparator :
    0 < q20Volume ∧ q20Volume < 7 ∧ 3 * ((20059 / 10000 : ℝ) * q20Volume) ^ 2 < 24 ^ 2 := by
  rw [q20_volume_exact]
  norm_num

theorem sharp_six (hl : SharpLocal (20059/10000) 1) (P : StationaryUnitPrism 6) :
    q20Volume < P.V := by
  by_contra! h
  have hj := P.cyclic_J_n6 (fun _ => 0)
  have he := sharp_global P (by norm_num) (by norm_num) hl (h.trans six_volume_bound)
    (by rw [show (2:ℝ)*1-1=1 by norm_num]; exact hj)
  have hs : P.V^2 ≤ q20Volume^2 := by nlinarith only [h,P.hVpos]
  norm_num at he
  nlinarith only [he,hs,sharp_comparator.2.2]

theorem sharp_seven (hl : SharpLocal (7/3) (19/20)) {n : ℕ} (hn : 7 ≤ n)
    (P : StationaryUnitPrism n) : 4 * Real.sqrt 3 < P.V := by
  by_contra! h
  have hj := P.correlation hn (fun _ => 0)
  have he := sharp_global P (by norm_num) (by norm_num) hl h
    (by rw [show (2:ℝ)*(19/20)-1=9/10 by norm_num]; exact hj)
  have ha : (7:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : P.V^2 ≤ (4 * Real.sqrt 3)^2 := by nlinarith only [h,P.hVpos]
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hs
  have hb : (7:ℝ)^2 ≤ (n:ℝ)^2 := by nlinarith only [ha]
  nlinarith only [he,hs,hb]

end
end SteinitzPrism
