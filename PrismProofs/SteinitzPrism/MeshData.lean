module

public import PrismProofs.SteinitzPrism.Mesh

@[expose] public section

namespace SteinitzPrism.Mesh
noncomputable section
open Finset
variable {n : ℕ}

def triMom (N o a b : Vec3) : Vec3 :=
  (volEdge N (a - o) (b - o) / 3) • (o + a + b)
def moment (P : Planes n) : Face n → Vec3
  | .inl s =>
      let N := P.normal (cap s)
      let o := P.level (cap s) • N
      (if s then (1 : ℝ) else -1) •
        ∑ i, triMom N o (vertex P s i) (vertex P s (succ i))
  | .inr i =>
      let N := P.normal (side i)
      let a := vertex P false (prev i)
      let b := vertex P false i
      let c := vertex P true i
      let d := vertex P true (prev i)
      triMom N a b c + triMom N a c d

def Tangent (P : Planes n) : Prop := ∀ j, P.level j = 1
def Centered (P : Planes n) : Prop := ∀ j, moment P j = area P j • P.normal j

def edgeMean (a b v w : Vec3) : ℝ :=
  (2 * dot3 v a * dot3 w a + dot3 v a * dot3 w b +
   dot3 v b * dot3 w a + 2 * dot3 v b * dot3 w b) / 6

def edgeTerm (P : Planes n) (v : Face n → Vec3) (i j : Face n) (a b : Vec3) : ℝ :=
  let c := dot3 (P.normal i) (P.normal j)
  let t := Real.sqrt (dot3 (b - a) (b - a)) / Real.sqrt (1 - c ^ 2)
  t * (2 * edgeMean a b (v i) (v j) -
    c * (edgeMean a b (v i) (v i) + edgeMean a b (v j) (v j)))
def variation (P : Planes n) (v : Face n → Vec3) : ℝ :=
  (∑ j, area P j * dot3 (v j) (v j)) +
  ∑ i, (edgeTerm P v (side i) (side (succ i)) (vertex P false i) (vertex P true i)
    + ∑ s : Bool, edgeTerm P v (cap s) (side i) (vertex P s (prev i)) (vertex P s i))
def Stable (P : Planes n) : Prop := ∀ v : Face n → Vec3,
  (∀ j, dot3 (v j) (P.normal j) = 0) → (∀ s, v (cap s) = 0) → 0 ≤ variation P v
def Framed (P : Planes n) : Prop := ∃ b c : ℝ, 0 ≤ b ∧ 0 < c ∧
  P.normal (cap true) = (b,0,c) ∧ P.normal (cap false) = (b,0,-c)
end
end SteinitzPrism.Mesh
