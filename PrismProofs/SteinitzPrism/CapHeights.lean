module

public import PrismProofs.SteinitzPrism.SideIncidence
public import PrismProofs.SteinitzPrism.SideSlack

@[expose] public section

/-! The height of a point on either cap is half the slack of the other
cap. Averaging the two endpoint heights gives the scale of its side chart. -/
namespace SteinitzPrism.Mesh.Side
open Basic Cap Finset
noncomputable section
variable {n : ℕ} {P : Planes n} {b c : ℝ}

def Heights (P : Planes n) (b : ℝ) (s : Bool) (i : Fin n) (k t : ℝ) : Prop :=
  1 - b * (vertex P s (prev i)).1 = k * (1 - t) ∧
  1 - b * (vertex P s i).1 = k * (1 + t)

theorem height_projection (h : OpenPrism P) (ht : Tangent P)
    (hp : P.normal (cap true) = (b,0,c)) (hm : P.normal (cap false) = (b,0,-c))
    (s : Bool) (i : Fin n) :
    1 - b * (vertex P s i).1 = (1 - dot3 (P.normal (cap (!s))) (vertex P s i)) / 2 := by
  have he := (on_three h s i).1.trans (ht _)
  cases s
  · rw [hm] at he
    change _ = (1 - dot3 (P.normal (cap true)) _) / 2
    rw [hp]
    simp only [dot3] at he ⊢
    linarith only [he]
  · rw [hp] at he
    change _ = (1 - dot3 (P.normal (cap false)) _) / 2
    rw [hm]
    simp only [dot3] at he ⊢
    linarith only [he]

theorem heights_top (h : OpenPrism P) (ht : Tangent P) (hc : Centered P)
    (hp : P.normal (cap true) = (b,0,c)) (hm : P.normal (cap false) = (b,0,-c)) (i : Fin n) :
    Heights P b true i ((shape P i).lowerK (P.normal (cap false)))
      ((shape P i).q / (1 - (shape P i).p)) := by
  unfold Heights
  rw [height_projection h ht hp hm,height_projection h ht hp hm]
  exact ⟨Quad.height_d (good h ht i) (balance hc i) (adj_lower h ht i),
    Quad.height_c (good h ht i) (balance hc i) (adj_lower h ht i)⟩

theorem heights_bottom (h : OpenPrism P) (ht : Tangent P) (hc : Centered P)
    (hp : P.normal (cap true) = (b,0,c)) (hm : P.normal (cap false) = (b,0,-c)) (i : Fin n) :
    Heights P b false i ((shape P i).upperK (P.normal (cap true)))
      ((shape P i).q / (1 + (shape P i).p)) := by
  unfold Heights
  rw [height_projection h ht hp hm,height_projection h ht hp hm]
  exact ⟨Quad.height_a (good h ht i) (balance hc i) (adj_upper h ht i),
    Quad.height_b (good h ht i) (balance hc i) (adj_upper h ht i)⟩

theorem height_max (h : OpenPrism P) (ht : Tangent P) (hc : Centered P)
    (hp : P.normal (cap true) = (b,0,c)) (hm : P.normal (cap false) = (b,0,-c))
    {s : Bool} {i : Fin n} {k q d : ℝ} (he : Heights P b s i k (q / d)) :
    k * (1 + |q| / d) ≤ 3 * (1 - b ^ 2) := by
  rcases le_total 0 q with hq|hq
  · rw [abs_of_nonneg hq,← he.2]
    exact cap_projection h ht hc hp hm s i
  · rw [abs_of_nonpos hq,neg_div,← sub_eq_add_neg,← he.1]
    exact cap_projection h ht hc hp hm s (prev i)

theorem height_moment (ht : Tangent P) (hc : Centered P)
    (hp : P.normal (cap true) = (b,0,c)) (hm : P.normal (cap false) = (b,0,-c))
    (s : Bool) (r : Fin n) (k t A : Fin n → ℝ)
    (he : ∀ i, Heights P b s i (k i) (t i))
    (ha : ∀ i, Fan.edge (axis P s) (corners P s) (prev i) = A i) :
    ∑ i, A i * (k i - (1 - b ^ 2)) = 0 := by
  have hx : (P.normal (cap s)).1 = b := by
    cases s
    · rw [hm]
    · rw [hp]
  have val (i : Fin n) : dot3 (-b,0,0) (corners P s i) =
      (1 - b * (vertex P s i).1) - (1 - b^2) := by
    rw [corners,dot_sub]
    simp only [dot3,hx]
    ring
  have H := centered_dot ht hc s r (-b,0,0)
  rw [← Flux.sum_prev r] at H
  apply (mul_eq_zero.mp (show (2:ℝ) * (∑ i, A i * (k i - (1 - b ^ 2))) = 0 by
    rw [mul_sum,← H]
    apply sum_congr rfl
    intro i _
    rw [next_prev,ha,val,val,(he i).1,(he i).2]
    ring)).resolve_left two_ne_zero

end
end SteinitzPrism.Mesh.Side
