module

public import PrismProofs.SteinitzPrism.LimitData

@[expose] public section

/-! A test for when a weak labeled configuration is still an open prism.
The three edge rays bound all linear objectives. The same argument
on a chosen face excludes an additional tight inequality at a corner. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Finset SphereProof
variable {n : ℕ} {d : Trace n}

def orientation (d : Trace n) (s : Bool) (i : Fin n) :=
  (if s then (1 : ℝ) else -1) * det3 (d.1 (cap s)) (d.1 (side i)) (d.1 (side (succ i)))

structure Weak (d : Trace n) : Prop where
  hn : 3 ≤ n
  unit : ∀ j, dot3 (d.1 j) (d.1 j) = 1
  oriented : ∀ s i, 0 ≤ orientation d s i
  feasible : ∀ s i, Inside (planes d) (d.2.2 s i)
  tight : ∀ s i j, incident s i j → dot3 (d.1 j) (d.2.2 s i) = d.2.1 j

def Regular (d : Trace n) := ∀ s i,
  det3 (d.1 (cap s)) (d.1 (side i)) (d.1 (side (succ i))) ≠ 0

abbrev corner (d : Trace n) (k : Bool × Fin n) := d.2.2 k.1 k.2

theorem Weak.three (w : Weak d) (s : Bool) (i : Fin n) :
    dot3 (d.1 (cap s)) (d.2.2 s i) = d.2.1 (cap s) ∧
    dot3 (d.1 (side i)) (d.2.2 s i) = d.2.1 (side i) ∧
    dot3 (d.1 (side (succ i))) (d.2.2 s i) = d.2.1 (side (succ i)) :=
  ⟨w.tight s i _ (Or.inl rfl),w.tight s i _ (Or.inr (Or.inl rfl)),
   w.tight s i _ (Or.inr (Or.inr rfl))⟩

theorem weak_of_open {P : Planes n} (h : OpenPrism P) : Weak (data P) :=
  ⟨h.hn,h.unit,fun s i => (h.orient s i).le,vertex_inside h,Basic.at_face h⟩

theorem regular_of_open {P : Planes n} (h : OpenPrism P) : Regular (data P) :=
  Basic.independent h

theorem vertex_of_planes (hd : Regular d) (s : Bool) (i : Fin n) (x : Vec3)
    (ha : dot3 (d.1 (cap s)) x = d.2.1 (cap s))
    (hb : dot3 (d.1 (side i)) x = d.2.1 (side i))
    (hc : dot3 (d.1 (side (succ i))) x = d.2.1 (side (succ i))) :
    vertex (planes d) s i = x := by
  have h := meet_of_dot _ _ _ x (hd s i)
  rw [ha,hb,hc] at h
  exact h

theorem Weak.corners (w : Weak d) (hd : Regular d) (s : Bool) (i : Fin n) :
    vertex (planes d) s i = d.2.2 s i :=
  vertex_of_planes hd s i _ (w.three s i).1 (w.three s i).2.1 (w.three s i).2.2

structure Edges (d : Trace n) : Prop where
  across : ∀ s i, dot3 (d.1 (cap s)) (d.2.2 (!s) i) < d.2.1 (cap s)
  forward : ∀ s i, dot3 (d.1 (side i)) (d.2.2 s (succ i)) < d.2.1 (side i)
  backward : ∀ s i, dot3 (d.1 (side (succ i))) (d.2.2 s (prev i)) < d.2.1 (side (succ i))

theorem edges_of_open {P : Planes n} (h : OpenPrism P) : Edges (data P) := by
  refine ⟨?_,Basic.forward h,Basic.backward h⟩
  intro s i
  simpa only [data,Bool.not_not] using Basic.opposite h (!s) i

theorem Weak.edges (w : Weak d) (hd : Regular d) (hi : Function.Injective (corner d)) :
    Edges d := by
  have hn : 2 ≤ n := le_trans (by decide) w.hn
  constructor
  · intro s i
    refine lt_of_le_of_ne (w.feasible (!s) i (cap s)) ?_
    intro e
    have b := w.three (!s) i
    have hc := vertex_of_planes hd s i _ e b.2.1 b.2.2
    have hh : (s,i) = (!s,i) := hi ((w.corners hd s i).symm.trans hc)
    cases s <;> simp at hh
  · intro s i
    refine lt_of_le_of_ne (w.feasible s (succ i) (side i)) ?_
    intro e
    have b := w.three s (succ i)
    have hc := vertex_of_planes hd s i _ b.1 e b.2.1
    have hh : (s,i) = (s,succ i) := hi ((w.corners hd s i).symm.trans hc)
    exact Basic.next_ne hn i (congrArg Prod.snd hh.symm)
  · intro s i
    refine lt_of_le_of_ne (w.feasible s (prev i) (side (succ i))) ?_
    intro e
    have b := w.three s (prev i)
    rw [Basic.next_prev] at b
    have hc := vertex_of_planes hd s i _ b.1 b.2.2 e
    have hh : (s,i) = (s,prev i) := hi ((w.corners hd s i).symm.trans hc)
    exact Basic.prev_ne hn i (congrArg Prod.snd hh.symm)

theorem linear_coordinates (a b c u : Vec3) (hd : det3 a b c ≠ 0) :
    ∃ l m p : ℝ, ∀ x, dot3 u x = l*dot3 a x + m*dot3 b x + p*dot3 c x := by
  refine ⟨dot3 u (cross3 b c)/det3 a b c,dot3 u (cross3 c a)/det3 a b c,
    dot3 u (cross3 a b)/det3 a b c,fun x => ?_⟩
  have hx := congrArg (dot3 u) (decomp a b c x)
  rw [dot_smul,dot_add,dot_add,dot_smul,dot_smul,dot_smul] at hx
  field_simp
  linear_combination hx

theorem coeff_bound {l r p : ℝ} (hr : r < 0) (hp : p ≤ 0)
    (hd : l*r ≤ 0 ∨ p = 0) : l*p ≤ 0 := by
  rcases hd with h|h
  · have hl : 0 ≤ l := by
      by_contra! hl
      exact (mul_pos_of_neg_of_neg hl hr).not_ge h
    exact mul_nonpos_of_nonneg_of_nonpos hl hp
  · rw [h,mul_zero]

theorem cone_bound (a b c u e f g x : Vec3) (hd : det3 a b c ≠ 0)
    (ha : dot3 a e < 0 ∧ dot3 b e = 0 ∧ dot3 c e = 0)
    (hb : dot3 b f < 0 ∧ dot3 a f = 0 ∧ dot3 c f = 0)
    (hc : dot3 c g < 0 ∧ dot3 a g = 0 ∧ dot3 b g = 0)
    (he : dot3 u e ≤ 0 ∨ dot3 a x = 0)
    (hf : dot3 u f ≤ 0 ∨ dot3 b x = 0)
    (hg : dot3 u g ≤ 0 ∨ dot3 c x = 0)
    (hax : dot3 a x ≤ 0) (hbx : dot3 b x ≤ 0) (hcx : dot3 c x ≤ 0) : dot3 u x ≤ 0 := by
  obtain ⟨l,m,p,proj⟩ := linear_coordinates a b c u hd
  rw [proj e,ha.2.1,ha.2.2,mul_zero,mul_zero,add_zero,add_zero] at he
  rw [proj f,hb.2.1,hb.2.2,mul_zero,mul_zero,zero_add,add_zero] at hf
  rw [proj g,hc.2.1,hc.2.2,mul_zero,mul_zero,zero_add,zero_add] at hg
  rw [proj x]
  exact add_nonpos (add_nonpos (coeff_bound ha.1 hax he) (coeff_bound hb.1 hbx hf))
    (coeff_bound hc.1 hcx hg)

end
end SteinitzPrism.Mesh.Closure
