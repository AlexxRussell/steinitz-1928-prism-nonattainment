module

public import PrismProofs.SteinitzPrism.FanMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! Change of variables on three real coordinates. The normalization of
the reference simplex will be fixed by partitioning the unit cube. -/
namespace SteinitzPrism.Mesh.Closure.Tiling
noncomputable section
open MeasureTheory

abbrev lebesgue : Measure Vec3 := MeasureTheory.volume

theorem haar3 : Measure.IsAddHaarMeasure lebesgue := by
  unfold lebesgue
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ),Measure.volume_eq_prod ℝ ℝ]
  have hR : Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure ℝ) := by infer_instance
  have h2 : Measure.IsAddHaarMeasure
      ((MeasureTheory.volume : Measure ℝ).prod (MeasureTheory.volume : Measure ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] haar3

def axes : Vec3 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun f := (f 0,f 1,f 2)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' r x := by funext i; fin_cases i <;> rfl

theorem axes_apply (x : Vec3) : axes x = ![x.1,x.2.1,x.2.2] := rfl
theorem axes_symm (f : Fin 3 → ℝ) : axes.symm f = (f 0,f 1,f 2) := rfl

def columns (a b c : Vec3) : Vec3 →ₗ[ℝ] Vec3 where
  toFun := blend a b c
  map_add' x y := by simp only [blend,Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' r x := by simp [blend,smul_add,mul_smul]

theorem columns_det (a b c : Vec3) : LinearMap.det (columns a b c) = det3 a b c := by
  let B := Module.Basis.ofEquivFun axes
  have h0 : B 0 = (1,0,0) := by
    simp [B,Module.Basis.coe_ofEquivFun,axes_symm]
  have h1 : B 1 = (0,1,0) := by
    simp [B,Module.Basis.coe_ofEquivFun,axes_symm]
  have h2 : B 2 = (0,0,1) := by
    simp [B,Module.Basis.coe_ofEquivFun,axes_symm]
  rw [← LinearMap.det_toMatrix B,Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply,h0,h1,h2]
  simp [B,axes_apply,columns,blend,dot3,det3,cross3]
  ring

structure Tetra where
  origin : Vec3
  a : Vec3
  b : Vec3
  c : Vec3

namespace Tetra
variable (D : Tetra)

def atPoint (u : Vec3) := D.origin + blend D.a D.b D.c u
def cell := D.atPoint '' weights
def det := det3 D.a D.b D.c

theorem compact : IsCompact D.cell := by
  apply weights_compact.image
  unfold atPoint blend
  fun_prop

theorem measure : lebesgue D.cell = ENNReal.ofReal |D.det| * lebesgue weights := by
  have he : D.cell = (fun x => -D.origin + x) ⁻¹' (columns D.a D.b D.c '' weights) := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,hu,by change blend D.a D.b D.c u = -D.origin + (D.origin + _); rw [neg_add_cancel_left]⟩
    · rintro ⟨u,hu,ha⟩
      change blend D.a D.b D.c u = -D.origin + x at ha
      exact ⟨u,hu,by rw [atPoint,ha,add_neg_cancel_left]⟩
  rw [he,measure_preimage_add,Measure.addHaar_image_linearMap,columns_det,det]

theorem measure_real : lebesgue.real D.cell = |D.det| * lebesgue.real weights := by
  rw [measureReal_def,measure,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),measureReal_def]

theorem null (h : D.det = 0) : lebesgue D.cell = 0 := by simp [measure,h]

def exceptional := ({D with a := 0} : Tetra).cell ∪
  ({D with b := 0} : Tetra).cell ∪ ({D with c := 0} : Tetra).cell

theorem exceptional_null : lebesgue D.exceptional = 0 := by
  apply measure_union_null
  · apply measure_union_null
    · exact null _ (by simp [det,det3,dot3])
    · exact null _ (by simp [det,det3,cross3,dot3])
  · exact null _ (by simp [det,det3,cross3,dot3])

theorem strict {x : Vec3} (hx : x ∈ D.cell) (he : x ∉ D.exceptional) :
    ∃ u, u ∈ weights ∧ positive u ∧ D.atPoint u = x := by
  obtain ⟨u,hu,rfl⟩ := hx
  refine ⟨u,hu,⟨?_,?_,?_⟩,rfl⟩
  · refine lt_of_le_of_ne hu.1.1 (fun h => he (.inl (.inl ⟨u,hu,?_⟩)))
    simp [atPoint,blend,← h]
  · refine lt_of_le_of_ne hu.1.2.1 (fun h => he (.inl (.inr ⟨u,hu,?_⟩)))
    simp [atPoint,blend,← h]
  · refine lt_of_le_of_ne hu.1.2.2 (fun h => he (.inr ⟨u,hu,?_⟩))
    simp [atPoint,blend,← h]

end Tetra
end
end SteinitzPrism.Mesh.Closure.Tiling
