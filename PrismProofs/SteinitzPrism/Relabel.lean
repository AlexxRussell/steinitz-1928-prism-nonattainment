module

public import PrismProofs.SteinitzPrism.Incidence
public import PrismProofs.SteinitzPrism.LimitMeasure

@[expose] public section

/-! Forget the orientation of the rings. The unsigned area formula agrees
with the oriented formula once the caps have been ordered. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open SphereProof Finset
variable {n : ℕ} {d : Trace n}

def swapFace : Face n → Face n
  | .inl s => cap (!s)
  | .inr i => side i

def exchange (P : Planes n) : Planes n :=
  ⟨fun j => P.normal (swapFace j),fun j => P.level (swapFace j)⟩

theorem swap_twice (j : Face n) : swapFace (swapFace j) = j := by
  cases j <;> simp [swapFace,side,cap]

theorem swap_incident (s : Bool) (i : Fin n) (j : Face n) :
    incident (!s) i (swapFace j) ↔ incident s i j := by
  cases j <;> simp [swapFace,incident,cap,side]

theorem exchange_vertex (P : Planes n) (s : Bool) (i : Fin n) :
    vertex (exchange P) s i = vertex P (!s) i := rfl

theorem Incidence.swap (h : Incidence (data (planes d))) :
    Incidence (data (exchange (planes d))) := by
  refine ⟨h.hn,fun j => h.unit (swapFace j),?_,?_⟩
  · intro s i j hij
    exact h.tight (!s) i _ ((swap_incident s i j).mpr hij)
  · intro s i j hij
    exact h.slack (!s) i _ (mt (swap_incident s i j).mp hij)

theorem Incidence.orientable (h : Incidence d) :
    OpenPrism (planes d) ∨ OpenPrism (exchange (planes d)) := by
  let i : Fin n := ⟨0,lt_of_lt_of_le (by decide : 0 < 3) h.hn⟩
  rcases (h.nonzero true i).lt_or_gt with hn|hp
  · right
    have hx : Incidence (data (planes d)) := by rw [h.recover]; exact h
    have hf := (h.opposite false i).mpr hn
    exact (Incidence.swap (d:=d) hx).positive i hf
  · exact .inl (h.positive i hp)

theorem body_exchange (P : Planes n) : body (exchange P) = body P := by
  ext x
  change (∀ j, dot3 (P.normal (swapFace j)) x ≤ P.level (swapFace j)) ↔ _
  refine ⟨fun h j => ?_,fun h j => h (swapFace j)⟩
  simpa only [swap_twice] using h (swapFace j)

theorem area_exchange (P : Planes n) (j : Face n) :
    area (exchange P) j = -area P (swapFace j) := by
  cases j with
  | inl s =>
    cases s <;> simp [area,exchange,swapFace,cap,side,vertex]
  | inr i =>
    change volEdge (P.normal (side i)) (vertex P false i - vertex P true (prev i))
      (vertex P false (prev i) - vertex P true i) = -area P (side i)
    simp only [area,side,volEdge]
    rw [← neg_sub (vertex P true (prev i)) (vertex P false i),
        ← neg_sub (vertex P true i) (vertex P false (prev i))]
    simp only [det3,dot3,cross3,Prod.fst_neg,Prod.snd_neg]
    ring

def unsignedSurface (d : Trace n) := ∑ j, |patch d j|
def unsignedVolume (d : Trace n) := (∑ j, d.2.1 j * |patch d j|) / 3
def unsignedRatio (d : Trace n) := unsignedSurface d ^ 3 / unsignedVolume d ^ 2

theorem unsigned_data {P : Planes n} (hp : OpenPrism P) :
    unsignedSurface (data P) = surface P ∧ unsignedVolume (data P) = volume P := by
  simp only [unsignedSurface,unsignedVolume,patch_data,fun j => abs_of_pos (area_pos hp j),
    surface,volume]
  exact ⟨trivial,rfl⟩

theorem sum_swap (f : Face n → ℝ) : ∑ j, f (swapFace j) = ∑ j, f j :=
  Equiv.sum_comp (⟨swapFace,swapFace,swap_twice,swap_twice⟩ : Equiv.Perm (Face n)) f

theorem unsigned_exchange (P : Planes n) :
    unsignedSurface (data (exchange P)) = unsignedSurface (data P) ∧
    unsignedVolume (data (exchange P)) = unsignedVolume (data P) := by
  simp only [unsignedSurface,unsignedVolume,patch_data,area_exchange,abs_neg]
  exact ⟨sum_swap (fun j => |area P j|),
    congrArg (fun t : ℝ => t / 3) (sum_swap (fun j => P.level j * |area P j|))⟩

theorem Incidence.represent (h : Incidence d) :
    ∃ P : Planes n, OpenPrism P ∧ body P = body (planes d) ∧
      surface P = unsignedSurface d ∧ volume P = unsignedVolume d := by
  rcases h.orientable with hp|hp
  · obtain ⟨hs,hv⟩ := unsigned_data hp
    rw [h.recover] at hs hv
    exact ⟨_,hp,rfl,hs.symm,hv.symm⟩
  · obtain ⟨hs,hv⟩ := unsigned_data hp
    rw [(unsigned_exchange _).1,h.recover] at hs
    rw [(unsigned_exchange _).2,h.recover] at hv
    exact ⟨_,hp,body_exchange _,hs.symm,hv.symm⟩

end
end SteinitzPrism.Mesh.Closure
