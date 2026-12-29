module

public import PrismProofs.SteinitzPrism.CapMoment
public import PrismProofs.SteinitzPrism.MeshCorner

@[expose] public section

namespace SteinitzPrism.Mesh.Cap
open Basic
noncomputable section
variable {n : ℕ} {P : Planes n} {b c : ℝ}

theorem slack_nonneg (h : OpenPrism P) (ht : Tangent P)
    (hp : P.normal (cap true) = (b,0,c)) (hm : P.normal (cap false) = (b,0,-c))
    (s : Bool) (i : Fin n) : 0 ≤ 1 - b * (vertex P s i).1 := by
  have p := admissible h s i (cap true)
  have m := admissible h s i (cap false)
  rw [ht,hp] at p
  rw [ht,hm] at m
  unfold dot3 at p m
  linarith only [p,m]

theorem cap_projection (h : OpenPrism P) (ht : Tangent P) (hc : Centered P)
    (hp : P.normal (cap true) = (b,0,c)) (hm : P.normal (cap false) = (b,0,-c))
    (s : Bool) (r : Fin n) : 1 - b * (vertex P s r).1 ≤ 3 * (1 - b^2) := by
  have val (i : Fin n) :
      1 - b^2 + dot3 (-b,0,0) (corners P s i) = 1 - b * (vertex P s i).1 := by
    rw [corners,dot_sub]
    have hx : (P.normal (cap s)).1 = b := by
      cases s
      · rw [hm]
      · rw [hp]
    simp only [dot3,hx]
    ring
  rw [← val]
  exact cap_value h ht hc s r (-b,0,0) _ (fun i => by
    rw [val]
    exact slack_nonneg h ht hp hm s i)

theorem middle (h : OpenPrism P) (ht : Tangent P) (hc : Centered P)
    (hb : 0 ≤ b) (hp : P.normal (cap true) = (b,0,c)) (hm : P.normal (cap false) = (b,0,-c)) :
    b = 0 ∨ 3 * b - 2 / b ≤ -1 := by
  rcases hb.eq_or_lt with hz|hpos
  · exact Or.inl hz.symm
  right
  obtain ⟨s,i,hi⟩ := left_witness (P := P) h ht
  have hu := cap_projection (P := P) h ht hc hp hm s i
  have hc' := mul_le_mul_of_nonneg_left hi hb
  field_simp
  linarith only [hu,hc']

end
end SteinitzPrism.Mesh.Cap
