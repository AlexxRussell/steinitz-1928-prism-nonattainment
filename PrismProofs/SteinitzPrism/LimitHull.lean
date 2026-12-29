module

public import PrismProofs.SteinitzPrism.LimitClosed
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-! The coordinates are a representation of the entire body. Equality of
the halfspace and convex hull descriptions persists at a full-dimensional
limit, including when some normals become dependent. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Finset SphereProof Filter Topology
variable {n : ℕ} {d : Trace n} {q : ℕ → Planes n} {P : Planes n}

def body (P : Planes n) : Set Vec3 := {x | Inside P x}
def hull (d : Trace n) : Set Vec3 := convexHull ℝ (Set.range (corner d))
def Supports (d : Trace n) (x : Vec3) :=
  ∀ u : Vec3, ∃ k, dot3 u x ≤ dot3 u (corner d k)

theorem hull_compact (d : Trace n) : IsCompact (hull d) :=
  (Set.finite_range (corner d)).isCompact_convexHull ℝ

theorem corner_mem (d : Trace n) (k : Bool × Fin n) : corner d k ∈ hull d :=
  subset_convexHull ℝ _ (Set.mem_range_self k)

theorem convex_body (P : Planes n) : Convex ℝ (body P) := by
  intro x hx y hy a b ha hb h j
  rw [dot_add,dot_smul,dot_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx j) ha)
    (mul_le_mul_of_nonneg_left (hy j) hb)).trans_eq (by rw [← add_mul,h,one_mul])

theorem Weak.hull_subset (w : Weak d) : hull d ⊆ body (planes d) := by
  refine convexHull_min ?_ (convex_body _)
  rintro _ ⟨k,rfl⟩
  exact w.feasible _ _

theorem dot_rep (f : StrongDual ℝ Vec3) : ∃ u, ∀ x, dot3 u x = f x := by
  refine ⟨(f (1,0,0),f (0,1,0),f (0,0,1)),fun x => ?_⟩
  have h : x = x.1 • ((1,0,0) : Vec3)+x.2.1 • ((0,1,0) : Vec3)+x.2.2 • ((0,0,1) : Vec3) := by
    ext <;> simp
  conv_rhs => rw [h]
  simp only [dot3,map_add,map_smul,smul_eq_mul]
  ring

theorem Supports.mem {x : Vec3} (h : Supports d x) : x ∈ hull d := by
  by_contra hx
  obtain ⟨f,t,ha,hb⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (hull_compact d).isClosed hx
  obtain ⟨u,he⟩ := dot_rep f
  obtain ⟨k,hk⟩ := h u
  rw [he,he] at hk
  exact (ha _ (corner_mem d k)).not_ge (hb.le.trans hk)

theorem body_eq (h : OpenPrism P) : body P = hull (data P) := by
  apply Set.Subset.antisymm _ (weak_of_open h).hull_subset
  exact fun x hx => Supports.mem (fun u => max_at_corner h u x hx)

theorem support_in_hull (w : Weak d) {x : Vec3} (h : x ∈ hull d) : Supports d x := by
  intro u
  have hn : (univ : Finset (Bool × Fin n)).Nonempty :=
    ⟨(true,⟨0,by have := w.hn; omega⟩),mem_univ _⟩
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun a => dot3 u (corner d a)) hn
  let A := {v | dot3 u v ≤ dot3 u (corner d k)}
  have ha : Convex ℝ A := by
    intro v hv z hz a b h₁ h₂ he
    change dot3 u (a • v + b • z) ≤ _
    rw [dot_add,dot_smul,dot_smul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hv h₁)
      (mul_le_mul_of_nonneg_left hz h₂)).trans_eq (by rw [← add_mul,he,one_mul])
  have hl : Set.range (corner d) ⊆ A := by
    rintro _ ⟨a,rfl⟩
    exact hk a (mem_univ _)
  exact ⟨k,convexHull_min hl ha h⟩

theorem strict_limit_mem (ho : ∀ k, OpenPrism (q k))
    (h : Tendsto (fun k => data (q k)) atTop (𝓝 d))
    (x : Vec3) (hx : ∀ j, dot3 (d.1 j) x < d.2.1 j) : x ∈ hull d := by
  apply Supports.mem
  intro u
  by_contra! hn
  have h1 : ∀ᶠ k in atTop, ∀ j, dot3 ((q k).normal j) x < (q k).level j := by
    apply eventually_all.mpr
    intro j
    have hf : Continuous (fun e : Trace n => dot3 (e.1 j) x) :=
      continuous_dot (by fun_prop) continuous_const
    have hg : Continuous (fun e : Trace n => e.2.1 j) := by fun_prop
    exact ((hf.tendsto d).comp h).eventually_lt ((hg.tendsto d).comp h) (hx j)
  have h2 : ∀ᶠ k in atTop, ∀ a, dot3 u (corner (data (q k)) a) < dot3 u x := by
    apply eventually_all.mpr
    intro a
    have hf : Continuous (fun e : Trace n => dot3 u (corner e a)) :=
      continuous_dot continuous_const (by unfold corner; fun_prop)
    exact ((hf.tendsto d).comp h).eventually_lt tendsto_const_nhds (hn a)
  obtain ⟨k,hk,hl⟩ := (h1.and h2).exists
  obtain ⟨a,ha⟩ := max_at_corner (ho k) u x (fun j => (hk j).le)
  exact (hl a).not_ge ha

theorem limit_body (ho : ∀ k, OpenPrism (q k))
    (h : Tendsto (fun k => data (q k)) atTop (𝓝 d)) {z : Vec3}
    (hz : ∀ j, dot3 (d.1 j) z < d.2.1 j) : body (planes d) = hull d := by
  apply Set.Subset.antisymm _ (weak_limit ho h).hull_subset
  intro x hx
  let y : ℝ → Vec3 := fun t => (1-t) • x + t • z
  have hy : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hc : Continuous y := by unfold y; fun_prop
    have hl := hc.continuousWithinAt (s:=Set.Ioi 0) (x:=0)
    simpa [ContinuousWithinAt,y] using hl
  apply (hull_compact d).isClosed.mem_of_tendsto hy
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with t ht ht'
  have h0 : 0 < t := ht
  have h1 : t < 1 := ht'
  apply strict_limit_mem ho h
  intro j
  unfold y
  rw [dot_add,dot_smul,dot_smul]
  have a : dot3 (d.1 j) x ≤ d.2.1 j := hx j
  exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h1.le))
    (mul_lt_mul_of_pos_left (hz j) h0)).trans_eq (by ring)

end
end SteinitzPrism.Mesh.Closure
