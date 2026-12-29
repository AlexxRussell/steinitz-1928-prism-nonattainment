module

public import PrismProofs.SteinitzPrism.LebesgueCube

@[expose] public section

/-! The signed volume equals the Lebesgue measure of the entire solid.
This applies to limiting configurations even when labels coalesce. -/
namespace SteinitzPrism.Mesh.Closure.Tiling
noncomputable section
open MeasureTheory SphereProof Filter Topology
attribute [local instance] haar3
variable {n : ℕ} {d : Trace n} {hn : 3 ≤ n} {p : ℕ → Planes n}
  {z : Vec3} {t : Tile n}

structure Geometric (d : Trace n) : Prop extends Partition d where
  exact_body : body (planes d) = hull d
  oriented : ∀ t, 0 ≤ twiceArea weak.hn d t

theorem geometric_limit (ho : ∀ k, OpenPrism (p k))
    (h : Tendsto (fun k => data (p k)) atTop (𝓝 d)) (hz : center d z) :
    Geometric d :=
  ⟨partition_limit ho h hz,limit_body ho h hz,twice_nonneg ho h⟩

theorem geometric_open {P : Planes n} (hp : OpenPrism P) : Geometric (data P) := by
  obtain ⟨z,hz⟩ := SphereProof.interior hp
  exact geometric_limit (p:=fun _ => P) (fun _ => hp) tendsto_const_nhds
    (z:=z) (fun j => sub_pos.mp (hz j))

def cellData (hn : 3 ≤ n) (d : Trace n) (z : Vec3) (t : Tile n) : Tetra :=
  ⟨z,base hn d t - z,firstEnd d t - z,lastEnd d t - z⟩

theorem cell_det (hn : 3 ≤ n) (d : Trace n) (z : Vec3) (t : Tile n) :
    (cellData hn d z t).det = jacobian hn d z t := rfl

theorem cell_volume (hn : 3 ≤ n) (d : Trace n) (z : Vec3) (t : Tile n) :
    lebesgue.real (cellData hn d z t).cell = tetrahedronVolume hn d z t := by
  rw [Tetra.measure_real,cell_det,Cube.simplex_volume,tetrahedronVolume]
  ring

theorem Geometric.union (g : Geometric d) (hz : center d z) :
    hull d = ⋃ t, (cellData hn d z t).cell := by
  ext x
  rw [g.solids z hz,Set.mem_iUnion]
  constructor
  · rintro ⟨t,u,hu,hs⟩
    exact ⟨t,u,hu,hs.symm⟩
  · rintro ⟨t,u,hu,hs⟩
    exact ⟨t,u,hu,hs.symm⟩

theorem Geometric.strict (g : Geometric d)
    (h : (cellData hn d z t).det ≠ 0) : 0 < twiceArea hn d t := by
  apply lt_of_le_of_ne (g.oriented t)
  intro he
  rw [cell_det,jacobian_eq g.weak,← he,mul_zero] at h
  exact h rfl

theorem Geometric.disjoint (g : Geometric d) (hz : center d z) :
    NoOverlap (cellData hn d z) := by
  intro i j u v hi hj hu hv he
  exact g.different z hz i j u v (g.strict hi) (g.strict hj) hu hv he

theorem Geometric.volume (g : Geometric d) : lebesgue.real (hull d) = volumeSum d := by
  obtain ⟨z,hz⟩ := g.center_exists
  rw [g.union (hn:=g.weak.hn) hz,cell_union (g.disjoint hz),← g.tetrahedra z hz]
  exact Finset.sum_congr rfl fun i _ =>
    ((cellData _ d z i).measure_real).symm.trans (cell_volume _ _ _ _)

theorem open_measure {P : Planes n} (hp : OpenPrism P) :
    lebesgue.real (body P) = Mesh.volume P := by
  rw [body_eq hp,(geometric_open hp).volume,volumeSum_data]

end
end SteinitzPrism.Mesh.Closure.Tiling
