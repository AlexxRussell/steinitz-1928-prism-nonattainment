module

public import PrismProofs.SteinitzPrism.SupportPyramid

@[expose] public section

/-! Combine all pieces belonging to the same supporting plane. A pyramid
may correspond to several labels at the limit, or to none. -/
namespace SteinitzPrism.Mesh.Closure.Tiling
noncomputable section
open MeasureTheory SphereProof
attribute [local instance] haar3
variable {n : ℕ} {d : Trace n} {hn : 3 ≤ n} {z : Vec3} {p : Plane}

def tilePlane (d : Trace n) (t : Tile n) : Plane := (d.1 t.1,d.2.1 t.1)

theorem Geometric.tile_support (g : Geometric d) (t : Tile n) :
    SupportsBody (hull d) (tilePlane d t) := by
  refine ⟨g.weak.unit _,fun x hx => g.weak.hull_subset hx t.1,firstEnd d t,?_,rim_dot g.weak _ _⟩
  exact corner_mem d (loc t.1 t.2)

theorem Geometric.center_mem (g : Geometric d) (hz : center d z) :
    z ∈ _root_.interior (hull d) := by rw [← g.exact_body]; exact center_interior hz

theorem Geometric.cell_pyramid (g : Geometric d) (hz : center d z) (t : Tile n) :
    (cellData hn d z t).cell ⊆ pyramidSet (hull d) z (tilePlane d t) := by
  rintro _ ⟨u,⟨⟨ha,hb,hc⟩,ht⟩,rfl⟩
  change solid hn d z t u ∈ pyramidSet (hull d) z (tilePlane d t)
  have ht₀ : 0 ≤ total u := add_nonneg (add_nonneg ha hb) hc
  rcases ht₀.eq_or_lt with he|he
  · have hu : u = 0 := by
      unfold total at he
      ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> linarith
    obtain ⟨y,hy,hf⟩ := (g.tile_support t).2.2
    exact ⟨y,0,hy,hf,le_rfl,zero_le_one,by simp [hu,solid,cone,blend]⟩
  let v := (total u)⁻¹ • u
  have h1 : total v = 1 := by
    change (total u)⁻¹*u.1+(total u)⁻¹*u.2.1+(total u)⁻¹*u.2.2 = 1
    rw [← mul_add,← mul_add]
    exact inv_mul_cancel₀ he.ne'
  have hv : nonneg v :=
    ⟨mul_nonneg (inv_nonneg.mpr ht₀) ha,mul_nonneg (inv_nonneg.mpr ht₀) hb,
      mul_nonneg (inv_nonneg.mpr ht₀) hc⟩
  refine ⟨triangle hn d t v,total u,?_,?_,ht₀,ht,?_⟩
  · rw [← g.exact_body]
    have hi := cone_inside (hn:=hn) (t:=t) g.weak hz (show v ∈ weights from ⟨hv,h1.le⟩)
    rw [solid,cone_face h1] at hi
    exact hi
  · exact (face_dot g.weak t v).trans (by rw [h1,one_mul]; rfl)
  · have heq : total u • v = u := smul_inv_smul₀ he.ne' _
    exact (congrArg (solid hn d z t) heq.symm).trans (radial _ _ _ _ _ h1 _)

theorem Geometric.cell_formula (g : Geometric d) (hz : center d z) (t : Tile n) :
    3 * lebesgue.real (cellData hn d z t).cell / height (tilePlane d t) z =
      triangleArea hn d t := by
  have hp : 0 < height (tilePlane d t) z := sub_pos.mpr (hz _)
  have ha : 0 ≤ jacobian hn d z t := by
    rw [jacobian_eq g.weak]
    exact mul_nonneg hp.le (g.oriented t)
  rw [cell_volume,tetrahedronVolume,abs_of_nonneg ha,jacobian_eq g.weak,triangle_eq g.weak (g.oriented t)]
  change 3 * (height (tilePlane d t) z * twiceArea hn d t / 6) / height (tilePlane d t) z = _
  field_simp
  ring

theorem Geometric.pyramid_split (g : Geometric d) (hz : center d z) (p : Plane) :
    lebesgue.real (pyramidSet (hull d) z p) =
      ∑ t : Tile n, lebesgue.real (pyramidSet (hull d) z p ∩ (cellData hn d z t).cell) := by
  let S := pyramidSet (hull d) z p
  let f (t : Tile n) := S ∩ (cellData hn d z t).cell
  have hi : S ⊆ hull d := pyramid_subset (convex_convexHull ℝ _) (interior_subset (g.center_mem hz))
  have he : S = ⋃ t, f t := by
    rw [← Set.inter_eq_left.mpr hi]
    conv_lhs => rhs; rw [g.union (hn:=hn) hz]
    exact Set.inter_iUnion _ _
  have hm (t : Tile n) : IsCompact (f t) :=
    (pyramid_compact (hull_compact d) z p).inter_right (cellData hn d z t).compact.isClosed
  have hd : Pairwise (fun i j => AEDisjoint lebesgue (f i) (f j)) := by
    intro i j hne
    have hs : f i ∩ f j ⊆ (cellData hn d z i).cell ∩ (cellData hn d z j).cell :=
      fun _ hx => ⟨hx.1.2,hx.2.2⟩
    exact measure_mono_null hs (cell_disjoint (g.disjoint (hn:=hn) hz) hne)
  change lebesgue.real S = ∑ t, lebesgue.real (f t)
  rw [he,measureReal_def,measure_iUnion₀ hd (fun t => (hm t).measurableSet.nullMeasurableSet),
    tsum_fintype,ENNReal.toReal_sum (fun t _ => (hm t).measure_lt_top.ne)]
  rfl

end
end SteinitzPrism.Mesh.Closure.Tiling
