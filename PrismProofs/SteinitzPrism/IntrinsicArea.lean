module

public import PrismProofs.SteinitzPrism.FaceContent

@[expose] public section

/-! The area is a function of the set alone. The sum over supporting
planes has finite support, also when several faces become coplanar. -/
namespace SteinitzPrism.Mesh.Closure.Tiling
noncomputable section
open MeasureTheory SphereProof Finset
variable {n : ℕ} {d : Trace n} {hn : 3 ≤ n} {z : Vec3} {p : Plane}

open Classical in
theorem Geometric.face (g : Geometric d) (hz : center d z) (p : Plane) :
    faceMeasure (hull d) z p =
      ∑ t : Tile n, if tilePlane d t = p then triangleArea hn d t else 0 := by
  unfold faceMeasure
  by_cases hp : SupportsBody (hull d) p
  · rw [ite_eq_left hp,g.pyramid_split (hn:=hn) hz,mul_sum,Finset.sum_div]
    refine sum_congr rfl fun t _ => ?_
    by_cases he : tilePlane d t = p
    · subst p
      rw [ite_eq_left rfl,Set.inter_eq_right.mpr (g.cell_pyramid hz t),g.cell_formula hz]
    · rw [ite_eq_right he]
      have hi := pyramid_disjoint hp (g.tile_support t) (g.center_mem hz) (Ne.symm he)
      have hs : pyramidSet (hull d) z p ∩ (cellData hn d z t).cell ⊆
          pyramidSet (hull d) z p ∩ pyramidSet (hull d) z (tilePlane d t) :=
        fun _ hx => ⟨hx.1,g.cell_pyramid hz t hx.2⟩
      rw [measureReal_def,measure_mono_null hs hi,ENNReal.toReal_zero,mul_zero,zero_div]
  · rw [ite_eq_right hp]
    symm
    exact sum_eq_zero fun t _ => ite_eq_right (fun he : tilePlane d t = p => hp (he ▸ g.tile_support t))

theorem Geometric.pyramids (g : Geometric d) (hz : center d z) :
    pyramidArea (hull d) z = areaSum d := by
  classical
  let S := (univ : Finset (Tile n)).image (tilePlane d)
  have mem (t : Tile n) : tilePlane d t ∈ S := mem_image_of_mem _ (mem_univ t)
  have only (p : Plane) (hp : p ∉ S) : faceMeasure (hull d) z p = 0 := by
    rw [g.face (hn:=g.weak.hn) hz]
    exact sum_eq_zero fun t _ => ite_eq_right (fun he : tilePlane d t = p => hp (he ▸ mem t))
  rw [pyramidArea,tsum_eq_sum only,← g.euclidean]
  simp_rw [g.face (hn:=g.weak.hn) hz]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_ite_eq,ite_eq_left (mem t)]

theorem Geometric.surface (g : Geometric d) : surfaceArea (hull d) = areaSum d := by
  obtain ⟨z,hz⟩ := g.center_exists
  have he : (_root_.interior (hull d)).Nonempty := ⟨z,g.center_mem hz⟩
  rw [surfaceArea,dite_eq_left he]
  have hc : he.choose ∈ _root_.interior (body (planes d)) := by
    rw [g.exact_body]
    exact he.choose_spec
  exact g.pyramids (interior_center g.weak hc)

theorem Geometric.ratio (g : Geometric d) :
    bodyQuotient (hull d) = areaSum d ^ 3 / volumeSum d ^ 2 := by
  rw [bodyQuotient,g.surface,g.volume]

theorem open_surface {P : Planes n} (hp : OpenPrism P) : surfaceArea (body P) = surface P := by
  rw [body_eq hp,(geometric_open hp).surface,areaSum_data]

theorem open_ratio {P : Planes n} (hp : OpenPrism P) : bodyQuotient (body P) = quotient P := by
  rw [bodyQuotient,open_surface hp,open_measure hp,quotient]

end
end SteinitzPrism.Mesh.Closure.Tiling
