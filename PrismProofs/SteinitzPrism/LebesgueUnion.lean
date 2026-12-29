module

public import PrismProofs.SteinitzPrism.LebesgueCell

@[expose] public section

namespace SteinitzPrism.Mesh.Closure.Tiling
noncomputable section
open MeasureTheory
attribute [local instance] haar3
variable {ι : Type} {F : ι → Tetra}

/-- The weights on coordinate planes may be shared. Their images have
Lebesgue measure zero, even when the defining linear map is singular. -/
def NoOverlap (F : ι → Tetra) : Prop :=
  ∀ i j u v, (F i).det ≠ 0 → (F j).det ≠ 0 → positive u → positive v →
    (F i).atPoint u = (F j).atPoint v → i = j

theorem cell_disjoint (h : NoOverlap F) {i j : ι} (hne : i ≠ j) :
    AEDisjoint lebesgue (F i).cell (F j).cell := by
  by_cases hi : (F i).det = 0
  · exact AEDisjoint.of_null_left ((F i).null hi)
  by_cases hj : (F j).det = 0
  · exact AEDisjoint.of_null_right ((F j).null hj)
  apply measure_mono_null _ (measure_union_null (F i).exceptional_null (F j).exceptional_null)
  intro x hx
  by_contra hx'
  obtain ⟨h1,h2⟩ := not_or.mp hx'
  obtain ⟨u,_,hu,he⟩ := (F i).strict hx.1 h1
  obtain ⟨v,_,hv,hf⟩ := (F j).strict hx.2 h2
  exact hne (h i j u v hi hj hu hv (he.trans hf.symm))

theorem cell_union [Fintype ι] (h : NoOverlap F) :
    lebesgue.real (⋃ i, (F i).cell) = ∑ i, |(F i).det| * lebesgue.real weights := by
  have hm (i : ι) : NullMeasurableSet (F i).cell lebesgue :=
    (F i).compact.measurableSet.nullMeasurableSet
  have hn (i : ι) : lebesgue (F i).cell ≠ ⊤ := (F i).compact.measure_lt_top.ne
  rw [measureReal_def,measure_iUnion₀ (fun _ _ hne => cell_disjoint h hne) hm,tsum_fintype,
    ENNReal.toReal_sum (fun i _ => hn i)]
  exact Finset.sum_congr rfl (fun i _ => (F i).measure_real)

end
end SteinitzPrism.Mesh.Closure.Tiling
