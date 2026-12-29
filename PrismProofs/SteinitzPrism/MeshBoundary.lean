module

public import PrismProofs.SteinitzPrism.CapMoment

@[expose] public section

/-! Pairwise cancellation of directed edges on the finite oriented prism. -/
namespace SteinitzPrism.Mesh.Flux
open Finset Basic
noncomputable section
variable {n : ℕ} {P : Planes n}

def perimeter (g : Vec3 → Vec3 → ℝ) (a b c : Vec3) : ℝ :=
  g a b + g b c + g c a

def ringSum (P : Planes n) (g : Vec3 → Vec3 → ℝ) (s : Bool) : ℝ :=
  ∑ i, g (vertex P s i) (vertex P s (succ i))

def rim (P : Planes n) (g : Vec3 → Vec3 → ℝ) : Face n → ℝ
  | .inl s => spin s * ringSum P g s
  | .inr i =>
    let a := vertex P false (prev i)
    let b := vertex P false i
    let c := vertex P true i
    let d := vertex P true (prev i)
    g a b + g b c + g c d + g d a

theorem cap_sum (P : Planes n) (g : Vec3 → Vec3 → ℝ) (hg : ∀ x y, g x y = -g y x)
    (s : Bool) (o : Vec3) (r : Fin n) :
    ∑ i, perimeter g o (vertex P s i) (vertex P s (succ i)) = ringSum P g s := by
  have aux (i : Fin n) : g (vertex P s (succ i)) o = -g o (vertex P s (succ i)) := hg _ _
  have hp := Fan.permute r (fun i => g o (vertex P s i))
  simp only [perimeter,aux,sum_add_distrib,sum_neg_distrib,ringSum]
  rw [hp]
  ring

theorem side_sum (P : Planes n) (g : Vec3 → Vec3 → ℝ) (hg : ∀ x y, g x y = -g y x)
    (i : Fin n) :
    perimeter g (vertex P false (prev i)) (vertex P false i) (vertex P true i) +
      perimeter g (vertex P false (prev i)) (vertex P true i) (vertex P true (prev i)) =
    rim P g (side i) := by
  simp only [rim,perimeter]
  rw [hg (vertex P true i) (vertex P false (prev i))]
  ring

theorem sum_prev (r : Fin n) (f : Fin n → ℝ) : ∑ i, f (prev i) = ∑ i, f i := by
  have h := Fan.permute r (fun i => f (prev i))
  simp only [prev_next] at h
  exact h.symm

theorem sum_faces (f : Face n → ℝ) :
    ∑ j, f j = f (cap true) + f (cap false) + ∑ i, f (side i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]

theorem cancel (P : Planes n) (g : Vec3 → Vec3 → ℝ) (hg : ∀ x y, g x y = -g y x) (r : Fin n) :
    ∑ j, rim P g j = 0 := by
  have h1 (s : Bool) : (∑ i, g (vertex P s (prev i)) (vertex P s i)) = ringSum P g s := by
    have hp := sum_prev r (fun i => g (vertex P s i) (vertex P s (succ i)))
    simp only [next_prev] at hp
    exact hp
  have h2 (i : Fin n) : g (vertex P true i) (vertex P true (prev i)) =
      -g (vertex P true (prev i)) (vertex P true i) := hg _ _
  have h3 (i : Fin n) : g (vertex P true (prev i)) (vertex P false (prev i)) =
      -g (vertex P false (prev i)) (vertex P true (prev i)) := hg _ _
  have h4 := sum_prev r (fun i => g (vertex P false i) (vertex P true i))
  rw [sum_faces]
  simp only [rim,spin,ite_true,Bool.false_eq_true,ite_false,h2,h3,
    sum_add_distrib,sum_neg_distrib,h4,h1]
  ring

end
end SteinitzPrism.Mesh.Flux
