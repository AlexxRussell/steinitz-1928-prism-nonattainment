module

public import PrismProofs.SteinitzPrism.LimitRay
public import PrismProofs.SteinitzPrism.LimitProjection
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Choose

@[expose] public section

/-! A finite substitute for integrating over directions. Place more
than twice as many points as faces on a parabolic arc in the triangle.
Project onto the boundary. Three hits belong to a common face. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Finset SphereProof
variable {n : ℕ} {P : Planes n} {v x y z : Vec3}

def count (n : ℕ) := Fintype.card (Face n)*2+1
def gap (n : ℕ) : ℝ := 1/(2*(count n:ℝ))
def sample (n : ℕ) (i : Fin (count n)) := (i.val:ℝ)*gap n

theorem gap_pos (n : ℕ) : 0 < gap n := by unfold gap count; positivity

theorem sample_bounds (n : ℕ) (i : Fin (count n)) :
    0 ≤ sample n i ∧ sample n i ≤ 1/2 := by
  have hi : (i.val:ℝ) ≤ count n := by exact_mod_cast i.isLt.le
  have hm : 0 < (count n:ℝ) := by unfold count; positivity
  unfold sample gap
  rw [← mul_div_assoc]
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith only [hi])⟩

theorem sample_gap {i j : Fin (count n)} (h : i ≠ j) :
    gap n ≤ |sample n i - sample n j| := by
  have h1 : (1:ℝ) ≤ |(i.val:ℝ)-j.val| := by
    rcases lt_or_gt_of_ne h with a|a
    · have ht : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from a)
      exact le_trans (by linarith only [ht]) (neg_le_abs _)
    · have ht : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from a)
      exact le_trans (by linarith only [ht]) (le_abs_self _)
  rw [sample,sample,← sub_mul,abs_mul,abs_of_pos (gap_pos _)]
  exact le_mul_of_one_le_left (gap_pos _).le h1

def rayHit (v a b o : Vec3) (s t : ℝ) := o+s • a+s^2 • b+t • v

theorem ray_area (v a b o : Vec3) (i j k u w r : ℝ) :
    det3 v (rayHit v a b o i u-rayHit v a b o k r)
      (rayHit v a b o j w-rayHit v a b o k r) =
    (i-k)*(j-k)*(j-i)*det3 v a b := by
  have aux (s t : ℝ) : rayHit v a b o s t-rayHit v a b o k r =
      (s-k) • a + (s^2-k^2) • b+(t-r) • v := by
    simp only [rayHit,sub_smul]
    abel
  have hv (x : Vec3) : det3 v v x = 0 := by rw [d_rot,d_rot,d_same]
  have hv' (x : Vec3) : det3 v x v = 0 := by rw [d_swap,hv,neg_zero]
  rw [aux,aux]
  simp only [d_add,d_radd,d_smul,d_rsmul,hv,hv',d_same]
  rw [d_swap v b a]
  ring

theorem many_hits (h : OpenPrism P) (hv : dot3 v v = 1)
    (hx : Inside P x) (hy : Inside P y) (hz : Inside P z) :
    ∃ (j : Face n) (a b c : Fin (count n)) (t u w : ℝ),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      On P j (rayHit v (x-z) (y-z) z (sample n a) t) ∧
      On P j (rayHit v (x-z) (y-z) z (sample n b) u) ∧
      On P j (rayHit v (x-z) (y-z) z (sample n c) w) := by
  classical
  have hv0 : v ≠ 0 := by intro he; rw [he,dot_zero] at hv; norm_num at hv
  have hits (i : Fin (count n)) : ∃ (j : Face n) (t : ℝ),
      On P j (rayHit v (x-z) (y-z) z (sample n i) t) := by
    obtain ⟨h0,h1⟩ := sample_bounds n i
    obtain ⟨j,t,_,ht⟩ := cast_ray h hv0
      (Inside.three hx hy hz h0 (sq_nonneg (sample n i)) (by nlinarith only [h0,h1]))
    exact ⟨j,t,ht⟩
  choose f t ht using hits
  have hc : Fintype.card (Face n)*2 < Fintype.card (Fin (count n)) := by simp [count]
  obtain ⟨j,hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f hc
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hj
  refine ⟨j,a,b,c,t a,t b,t c,hab,hac,hbc,?_,?_,?_⟩
  · rw [← (mem_filter.mp ha).2]; exact ht a
  · rw [← (mem_filter.mp hb).2]; exact ht b
  · rw [← (mem_filter.mp hc').2]; exact ht c

def multiplier (n : ℕ) : ℝ := 4*((n:ℝ)+4)^2 / gap n^3

theorem multiplier_pos (n : ℕ) : 0 < multiplier n := by
  have := gap_pos n
  unfold multiplier
  positivity

theorem triangle_estimate (h : OpenPrism P) (hv : dot3 v v = 1)
    (hx : Inside P x) (hy : Inside P y) (hz : Inside P z) :
    |det3 v (x-z) (y-z)| ≤ multiplier n*surface P := by
  obtain ⟨j,i,k,m,t,u,w,hik,him,hkm,h₁,h₂,h₃⟩ := many_hits h hv hx hy hz
  have he := projected_face h h₁ h₂ h₃ hv
  rw [ray_area,abs_mul,abs_mul,abs_mul] at he
  have hg := gap_pos n
  have hh : gap n^3 ≤
      |sample n i-sample n m| * |sample n k-sample n m| * |sample n k-sample n i| := by
    rw [show gap n^3 = gap n*gap n*gap n by ring]
    exact mul_le_mul (mul_le_mul (sample_gap him) (sample_gap hkm) hg.le
      (abs_nonneg _)) (sample_gap hik.symm) hg.le (by positivity)
  rw [multiplier,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans he

end
end SteinitzPrism.Mesh.Closure
