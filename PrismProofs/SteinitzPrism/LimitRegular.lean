module

public import PrismProofs.SteinitzPrism.LimitFace

@[expose] public section

namespace SteinitzPrism.Mesh.Closure
noncomputable section
open SphereProof
variable {n : ℕ} {d : Trace n}

def exposure (d : Trace n) (s : Bool) (i : Fin n) :=
  d.1 (cap s) + d.1 (side i) + d.1 (side (succ i))

theorem exposure_eq (d : Trace n) (s : Bool) (i : Fin n) (x : Vec3) :
    dot3 (exposure d s i) x = dot3 (d.1 (cap s)) x + dot3 (d.1 (side i)) x +
      dot3 (d.1 (side (succ i))) x := by
  simp [exposure,dot3]
  ring

theorem Weak.exposed (w : Weak d) (hd : Regular d) (s : Bool) (i : Fin n)
    (x : Vec3) (hx : Inside (planes d) x)
    (hm : dot3 (exposure d s i) (d.2.2 s i) ≤ dot3 (exposure d s i) x) :
    d.2.2 s i = x := by
  have a : dot3 (d.1 (cap s)) x ≤ d.2.1 (cap s) := hx _
  have b : dot3 (d.1 (side i)) x ≤ d.2.1 (side i) := hx _
  have c : dot3 (d.1 (side (succ i))) x ≤ d.2.1 (side (succ i)) := hx _
  have v := w.three s i
  rw [exposure_eq,exposure_eq,v.1,v.2.1,v.2.2] at hm
  rw [← w.corners hd s i]
  exact vertex_of_planes hd s i x (by linarith only [hm,a,b,c])
    (by linarith only [hm,a,b,c]) (by linarith only [hm,a,b,c])

theorem Weak.recognize (w : Weak d) (hd : Regular d) (hi : Function.Injective (corner d)) :
    OpenPrism (planes d) ∧ data (planes d) = d := by
  have e := w.edges hd hi
  have ho : OpenPrism (planes d) := by
    refine ⟨w.hn,w.unit,fun s i => ?_,?_⟩
    · apply lt_of_le_of_ne (w.oriented s i)
      exact (mul_ne_zero (by split <;> norm_num) (hd s i)).symm
    · intro s i j hj
      rw [w.corners hd]
      refine lt_of_le_of_ne (w.feasible s i j) ?_
      intro ht
      obtain ⟨t,k,hk,hm⟩ := w.face_max hd e (exposure d s i) _ j ⟨w.feasible s i,ht⟩
      have he := w.exposed hd s i _ (w.feasible t k) hm
      have hsi : (s,i) = (t,k) := hi he
      have hs : s = t := congrArg Prod.fst hsi
      have hk' : i = k := congrArg Prod.snd hsi
      exact hj (hs.symm ▸ hk'.symm ▸ hk)
  exact ⟨ho,Prod.ext rfl (Prod.ext rfl (funext fun s => funext (w.corners hd s)))⟩

def Degenerates (d : Trace n) :=
  (∃ a b : Bool × Fin n, a ≠ b ∧ corner d a = corner d b) ∨
  ∃ (s : Bool) (i : Fin n),
    det3 (d.1 (cap s)) (d.1 (side i)) (d.1 (side (succ i))) = 0

theorem Weak.classify (w : Weak d) :
    Degenerates d ∨ (OpenPrism (planes d) ∧ data (planes d) = d) := by
  classical
  by_cases h : Degenerates d
  · exact Or.inl h
  right
  apply w.recognize
  · intro s i he
    exact h (Or.inr ⟨s,i,he⟩)
  · intro a b he
    by_contra hne
    exact h (Or.inl ⟨a,b,hne,he⟩)

end
end SteinitzPrism.Mesh.Closure
