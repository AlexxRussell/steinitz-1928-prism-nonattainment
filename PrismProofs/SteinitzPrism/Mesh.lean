module

public import PrismProofs.SteinitzPrism.Comparators

@[expose] public section

/-! Coordinates for the open prism type. A corner is indexed by its cap and
the side preceding it. The upper boundary runs counterclockwise seen from
outside. All face areas use the signed polygon formula. -/
namespace SteinitzPrism.Mesh
noncomputable section
open Finset

abbrev Face (n : ℕ) := Sum Bool (Fin n)
abbrev cap {n : ℕ} (s : Bool) : Face n := Sum.inl s
abbrev side {n : ℕ} (i : Fin n) : Face n := Sum.inr i
def succ {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
def prev {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

structure Planes (n : ℕ) where
  normal : Face n → Vec3
  level : Face n → ℝ

variable {n : ℕ}
def meet (a b c : Vec3) (x y z : ℝ) : Vec3 :=
  (det3 a b c)⁻¹ • (x • cross3 b c + y • cross3 c a + z • cross3 a b)
def vertex (P : Planes n) (s : Bool) (i : Fin n) : Vec3 :=
  meet (P.normal (cap s)) (P.normal (side i)) (P.normal (side (succ i)))
    (P.level (cap s)) (P.level (side i)) (P.level (side (succ i)))
def incident (s : Bool) (i : Fin n) (j : Face n) : Prop :=
  j = cap s ∨ j = side i ∨ j = side (succ i)
def volEdge (N x y : Vec3) : ℝ := det3 N x y / 2
def area (P : Planes n) : Face n → ℝ
  | .inl s => (if s then (1 : ℝ) else -1) *
      ∑ i, volEdge (P.normal (cap s)) (vertex P s i) (vertex P s (succ i))
  | .inr i =>
      let a := vertex P false (prev i)
      let b := vertex P false i
      let c := vertex P true i
      let d := vertex P true (prev i)
      volEdge (P.normal (side i)) (c - a) (d - b)
def surface (P : Planes n) : ℝ := ∑ j, area P j
def volume (P : Planes n) : ℝ := (∑ j, P.level j * area P j) / 3
def quotient (P : Planes n) : ℝ := surface P ^ 3 / volume P ^ 2
structure OpenPrism (P : Planes n) : Prop where
  hn : 3 ≤ n
  unit : ∀ j, dot3 (P.normal j) (P.normal j) = 1
  orient : ∀ (s : Bool) i, 0 < (if s then (1 : ℝ) else -1) *
    det3 (P.normal (cap s)) (P.normal (side i)) (P.normal (side (succ i)))
  strict : ∀ s i j, ¬ incident s i j → dot3 (P.normal j) (vertex P s i) < P.level j
def Minimum (P : Planes n) : Prop :=
  OpenPrism P ∧ ∀ Q : Planes n, OpenPrism Q → quotient P ≤ quotient Q

end
end SteinitzPrism.Mesh
