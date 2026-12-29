module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

noncomputable section

/-!
# Non-attainment for convex prisms with at least six sides

A face is a cap or a member of the side cycle. Plane normals at the two
caps are independent data. The surface formula uses pyramid volumes and
applies without changing coordinates when a limiting body loses a face.
-/

namespace SteinitzPrism

/-- Three real Cartesian coordinates. -/
abbrev Vec3 := ℝ × ℝ × ℝ

/-- Euclidean scalar product. -/
def dot3 (u v : Vec3) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Oriented vector product. -/
def cross3 (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Scalar triple product, zero for a dependent triple. -/
def det3 (a b c : Vec3) : ℝ := dot3 a (cross3 b c)

namespace Mesh

/-- The two caps and the n quadrilateral side faces. -/
abbrev Face (n : ℕ) := Sum Bool (Fin n)

/-- The cap indexed by s. -/
abbrev cap {n : ℕ} (s : Bool) : Face n := Sum.inl s

/-- The side at position i in the cycle. -/
abbrev side {n : ℕ} (i : Fin n) : Face n := Sum.inr i

/-- Next side in cyclic order. -/
def succ {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

/-- One outward normal and support number per face. -/
structure Planes (n : ℕ) where
  normal : Face n → Vec3
  level : Face n → ℝ

variable {n : ℕ}

/-- The three prescribed faces at vertex (s,i). -/
def incident (s : Bool) (i : Fin n) (j : Face n) : Prop :=
  j = cap s ∨ j = side i ∨ j = side (succ i)

namespace Closure

/-- Normals, support numbers and the 2n labelled vertices. -/
abbrev Trace (n : ℕ) := (Face n → Vec3) × (Face n → ℝ) × (Bool → Fin n → Vec3)

/-- Forget the vertices of a labelled configuration. -/
def planes (d : Trace n) : Planes n := ⟨d.1,d.2.1⟩

/-- Membership in all the closed half-spaces. -/
def Inside (P : Planes n) (x : Vec3) := ∀ j, dot3 (P.normal j) x ≤ P.level j

/-- The triple product with the sign chosen according to the cap. -/
def orientation (d : Trace n) (s : Bool) (i : Fin n) :=
  (if s then (1 : ℝ) else -1) * det3 (d.1 (cap s)) (d.1 (side i)) (d.1 (side (succ i)))

/-- Unit normals, nonnegative orientation, feasible vertices and the prescribed equalities. -/
structure Weak (d : Trace n) : Prop where
  hn : 3 ≤ n
  unit : ∀ j, dot3 (d.1 j) (d.1 j) = 1
  oriented : ∀ s i, 0 ≤ orientation d s i
  feasible : ∀ s i, Inside (planes d) (d.2.2 s i)
  tight : ∀ s i j, incident s i j → dot3 (d.1 j) (d.2.2 s i) = d.2.1 j

/-- Vertex specified by a cap and a side index. -/
abbrev corner (d : Trace n) (k : Bool × Fin n) := d.2.2 k.1 k.2

/-- Intersection of the closed half-spaces. -/
def body (P : Planes n) : Set Vec3 := {x | Inside P x}

/-- Convex hull of the proposed vertices. -/
def hull (d : Trace n) : Set Vec3 := convexHull ℝ (Set.range (corner d))

/-- A realization of the prism incidence pattern with strict slack at every other face. -/
structure Incidence (d : Trace n) : Prop where
  hn : 3 ≤ n
  unit : ∀ j, dot3 (d.1 j) (d.1 j) = 1
  tight : ∀ s i j, incident s i j → dot3 (d.1 j) (d.2.2 s i) = d.2.1 j
  slack : ∀ s i j, ¬ incident s i j → dot3 (d.1 j) (d.2.2 s i) < d.2.1 j

/-- Two vertices coincide or a triple of incident normals is dependent. -/
def Degenerates (d : Trace n) :=
  (∃ a b : Bool × Fin n, a ≠ b ∧ corner d a = corner d b) ∨
  ∃ (s : Bool) (i : Fin n),
    det3 (d.1 (cap s)) (d.1 (side i)) (d.1 (side (succ i))) = 0

namespace Tiling
open MeasureTheory

/-- Standard Lebesgue measure in the three coordinates. -/
abbrev lebesgue : Measure Vec3 := MeasureTheory.volume

/-- A normal and a support number. -/
abbrev Plane := Vec3 × ℝ

/-- A unit normal bounds the body on one side with nonempty contact. -/
def SupportsBody (K : Set Vec3) (p : Plane) : Prop :=
  dot3 p.1 p.1 = 1 ∧ (∀ x ∈ K, dot3 p.1 x ≤ p.2) ∧ ∃ x ∈ K, dot3 p.1 x = p.2

/-- Signed distance from z to a supporting plane with unit normal. -/
def height (p : Plane) (z : Vec3) : ℝ := p.2 - dot3 p.1 z

/-- Cone segments from z to the contact set. -/
def pyramidSet (K : Set Vec3) (z : Vec3) (p : Plane) : Set Vec3 :=
  {x | ∃ (y : Vec3) (r : ℝ), y ∈ K ∧ dot3 p.1 y = p.2 ∧ 0 ≤ r ∧ r ≤ 1 ∧ x = z + r • (y-z)}

open Classical in
/-- Three times pyramid volume divided by height for a supporting plane, zero otherwise. -/
def faceMeasure (K : Set Vec3) (z : Vec3) (p : Plane) : ℝ :=
  if SupportsBody K p then 3 * lebesgue.real (pyramidSet K z p) / height p z else 0

/-- Sum of the contributions from all unit supporting planes. -/
def pyramidArea (K : Set Vec3) (z : Vec3) := ∑' p : Plane, faceMeasure K z p

open Classical in
/-- Pyramid area from an interior point, extended by zero for bodies with empty interior. -/
def surfaceArea (K : Set Vec3) :=
  if h : (_root_.interior K).Nonempty then pyramidArea K h.choose else 0

/-- Cube of area divided by the square of volume. -/
def bodyQuotient (K : Set Vec3) := surfaceArea K ^ 3 / lebesgue.real K ^ 2

end Tiling
open Tiling Filter Topology

/-- A body admitting a realization of the prism incidence pattern. -/
def PrismBody (n : ℕ) (K : Set Vec3) :=
  ∃ d : Trace n, Incidence d ∧ body (planes d) = K

/-- All quotients attained by bodies of this prism type. -/
def bodyValues (n : ℕ) := {r : ℝ | ∃ K, PrismBody n K ∧ bodyQuotient K = r}

/-- Sequence of prisms with quotients converging to their infimum. -/
def TowardsInfimum (n : ℕ) (A : ℕ → Set Vec3) :=
  (∀ k, PrismBody n (A k)) ∧ Tendsto (fun k => bodyQuotient (A k)) atTop (𝓝 (sInf (bodyValues n)))

/-- A positive homothety followed by translation, fixing unit volume and a vertex at zero while preserving the quotient. -/
structure ScaledCopy (n : ℕ) (K L : Set Vec3) : Prop where
  similarity : ∃ r : ℝ, 0 < r ∧ ∃ z : Vec3, L = (fun x => r • x + z) '' K
  valid : PrismBody n L
  marked : ∃ d : Trace n, Incidence d ∧ body (planes d) = L ∧ ∃ i : Fin n, i.val = 0 ∧ d.2.2 true i = 0
  volume_one : lebesgue.real L = 1
  unchanged : bodyQuotient L = bodyQuotient K

end Closure
end Mesh
end SteinitzPrism

open SteinitzPrism SteinitzPrism.Mesh SteinitzPrism.Mesh.Closure
open SteinitzPrism.Mesh.Closure.Tiling Filter Topology

/-- A compact unit-volume polyhedron at the infimum, with a different
combinatorial type and a singular limiting configuration. -/
def BoundaryPolyhedron (n : ℕ) (K : Set Vec3) :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ lebesgue.real K = 1 ∧
  bodyQuotient K = sInf (bodyValues n) ∧ ¬ PrismBody n K ∧
  ∃ d : Trace n, K = hull d ∧ Weak d ∧ body (planes d) = hull d ∧ Degenerates d

/-- Strict improvement, non-attainment, existence of minimizing sequences,
compactness after normalization and the change of type at every compact
nonempty unit-volume limit. -/
theorem steinitz_prism_full :
    ∀ n : ℕ, 6 ≤ n →
    (∃ K, PrismBody n K) ∧ 0 < sInf (bodyValues n) ∧
    (∀ K, PrismBody n K → IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      0 < surfaceArea K ∧ 0 < lebesgue.real K ∧
      sInf (bodyValues n) < bodyQuotient K ∧
      ∃ L, PrismBody n L ∧ bodyQuotient L < bodyQuotient K) ∧
    (∃ A, TowardsInfimum n A) ∧
    (∀ A, TowardsInfimum n A →
      ∃ (B : ℕ → Set (ℝ × ℝ × ℝ)) (φ : ℕ → ℕ) (K : Set (ℝ × ℝ × ℝ)),
        (∀ k, ScaledCopy n (A k) (B k)) ∧ StrictMono φ ∧
        BoundaryPolyhedron n K ∧ Tendsto (fun k => Metric.hausdorffDist (B (φ k)) K) atTop (𝓝 0)) ∧
    ∀ A K, TowardsInfimum n A → (∀ k, lebesgue.real (A k) = 1) → IsCompact K → K.Nonempty →
      Tendsto (fun k => Metric.hausdorffDist (A k) K) atTop (𝓝 0) → BoundaryPolyhedron n K := by
  sorry

/-- Every converging labelling of a unit-volume minimizing sequence becomes singular. -/
theorem steinitz_prism_labels (n : ℕ) (hn : 6 ≤ n) :
    let V := (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)).real
    let I := fun K => Tiling.surfaceArea K ^ 3 / V K ^ 2
    let b := sInf {r : ℝ | ∃ K, (∃ d : Trace n, Incidence d ∧ body (planes d) = K) ∧ I K = r}
    ∀ (u : ℕ → Trace n) (c : Face n → Vec3) (v : Bool → Fin n → Vec3),
      (∀ k, Incidence (u k)) → (∀ k, V (body (planes (u k))) = 1) →
      Filter.Tendsto (fun k => I (body (planes (u k)))) Filter.atTop (nhds b) →
      Filter.Tendsto (fun k => (u k).1) Filter.atTop (nhds c) →
      Filter.Tendsto (fun k => (u k).2.2) Filter.atTop (nhds v) →
      (∃ a b : Bool × Fin n, a ≠ b ∧ v a.1 a.2 = v b.1 b.2) ∨
      ∃ (s : Bool) (i : Fin n), det3 (c (cap s)) (c (side i)) (c (side (succ i))) = 0 := by
  sorry

/-- Uniform separation in the vertex and normal tests gives a positive gap above the infimum. -/
theorem steinitz_prism_margin (n : ℕ) (hn : 6 ≤ n) (ε : ℝ) (he : 0 < ε) :
    let V := (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)).real
    let I := fun K => Tiling.surfaceArea K ^ 3 / V K ^ 2
    let b := sInf {r : ℝ | ∃ K, (∃ d : Trace n, Incidence d ∧ body (planes d) = K) ∧ I K = r}
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Trace n, Incidence u → V (body (planes u)) = 1 →
      (∀ a b : Bool × Fin n, a ≠ b →
        ε ≤ dot3 (u.2.2 a.1 a.2 - u.2.2 b.1 b.2) (u.2.2 a.1 a.2 - u.2.2 b.1 b.2)) →
      (∀ s i, ε ≤ |det3 (u.1 (cap s)) (u.1 (side i)) (u.1 (side (succ i)))|) →
      b + δ ≤ I (body (planes u)) := by
  sorry
