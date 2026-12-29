module

public import PrismProofs.SteinitzPrism.LebesgueUnion

@[expose] public section

/-! The six coordinate orderings of the unit cube give six tetrahedra of
equal measure. Shared faces are null by the singular determinant case. -/
namespace SteinitzPrism.Mesh.Closure.Tiling.Cube
noncomputable section
open MeasureTheory Set

def piece : Fin 6 → Tetra
  | 0 => ⟨0,(1,1,1),(0,1,1),(0,0,1)⟩
  | 1 => ⟨0,(1,1,1),(0,1,1),(0,1,0)⟩
  | 2 => ⟨0,(1,1,1),(1,0,1),(0,0,1)⟩
  | 3 => ⟨0,(1,1,1),(1,0,1),(1,0,0)⟩
  | 4 => ⟨0,(1,1,1),(1,1,0),(0,1,0)⟩
  | 5 => ⟨0,(1,1,1),(1,1,0),(1,0,0)⟩

def perm (x : Vec3) : Fin 6 → Vec3
  | 0 => (x.1,x.2.1,x.2.2)
  | 1 => (x.1,x.2.2,x.2.1)
  | 2 => (x.2.1,x.1,x.2.2)
  | 3 => (x.2.1,x.2.2,x.1)
  | 4 => (x.2.2,x.1,x.2.1)
  | 5 => (x.2.2,x.2.1,x.1)

def cube := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
def ordered (x : Vec3) := x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2
def increasing (x : Vec3) := x.1 < x.2.1 ∧ x.2.1 < x.2.2

theorem unit_measure : lebesgue.real cube = 1 := by
  rw [measureReal_def,lebesgue,cube,Measure.volume_eq_prod ℝ (ℝ × ℝ),Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_prod,Measure.prod_prod,Real.volume_Icc]
  norm_num

theorem det_piece (i : Fin 6) : |(piece i).det| = 1 := by
  fin_cases i <;> norm_num [piece,Tetra.det,det3,dot3,cross3]

theorem sorted (i : Fin 6) (u : Vec3) :
    perm ((piece i).atPoint u) i = (u.1,u.1+u.2.1,total u) := by
  fin_cases i <;> simp [perm,Tetra.atPoint,piece,blend,total]

theorem injective (i : Fin 6) {x y : Vec3} (h : perm x i = perm y i) : x = y := by
  fin_cases i <;> simp [perm] at h <;> ext <;> tauto

theorem invariant (i : Fin 6) (x : Vec3) : perm x i ∈ cube ↔ x ∈ cube := by
  obtain ⟨a,b,c⟩ := x
  fin_cases i <;> simp [cube,perm] <;> tauto

theorem sorting (x : Vec3) : ∃ i, ordered (perm x i) := by
  obtain ⟨a,b,c⟩ := x
  rcases le_total a b with h|h
  · rcases le_total b c with k|k
    · exact ⟨0,h,k⟩
    rcases le_total a c with l|l
    · exact ⟨1,l,k⟩
    · exact ⟨4,l,h⟩
  · rcases le_total a c with k|k
    · exact ⟨2,h,k⟩
    rcases le_total b c with l|l
    · exact ⟨3,l,k⟩
    · exact ⟨5,l,h⟩

theorem cube_eq : cube = ⋃ i, (piece i).cell := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := sorting x
    let y := perm x i
    have hy : y ∈ cube := (invariant i x).mpr hx
    have ho : y.1 ≤ y.2.1 ∧ y.2.1 ≤ y.2.2 := hi
    let u : Vec3 := (y.1,y.2.1-y.1,y.2.2-y.2.1)
    have hs : total u = y.2.2 := by unfold u; simp only [total]; ring
    refine ⟨i,u,⟨⟨hy.1.1,sub_nonneg.mpr ho.1,sub_nonneg.mpr ho.2⟩,hs.trans_le hy.2.2.2⟩,?_⟩
    apply injective i
    rw [sorted,hs]
    change (y.1,y.1+(y.2.1-y.1),y.2.2) = y
    rw [add_sub_cancel]
  · rintro ⟨i,u,⟨⟨ha,hb,hc⟩,ht⟩,rfl⟩
    rw [← invariant i,sorted]
    have h0 := add_nonneg ha hb
    have h1 : u.1 + u.2.1 ≤ 1 := (le_add_of_nonneg_right hc).trans ht
    exact ⟨⟨ha,(le_add_of_nonneg_right hb).trans h1⟩,⟨h0,h1⟩,add_nonneg h0 hc,ht⟩

theorem order_unique (x : Vec3) (i j : Fin 6)
    (hi : increasing (perm x i)) (hj : increasing (perm x j)) : i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl |
    (simp [increasing,perm] at hi hj; linarith only [hi.1,hi.2,hj.1,hj.2])

theorem increasing_piece (i : Fin 6) {u : Vec3} (hu : positive u) :
    increasing (perm ((piece i).atPoint u) i) := by
  rw [sorted]
  exact ⟨lt_add_of_pos_right _ hu.2.1,lt_add_of_pos_right _ hu.2.2⟩

theorem no_overlap : NoOverlap piece := by
  intro i j u v _ _ hu hv he
  exact order_unique ((piece i).atPoint u) i j (increasing_piece i hu) (he.symm ▸ increasing_piece j hv)

theorem simplex_volume : lebesgue.real weights = 1 / 6 := by
  have h := unit_measure
  rw [cube_eq,cell_union no_overlap] at h
  simp only [det_piece,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  linarith only [h]

end
end SteinitzPrism.Mesh.Closure.Tiling.Cube
