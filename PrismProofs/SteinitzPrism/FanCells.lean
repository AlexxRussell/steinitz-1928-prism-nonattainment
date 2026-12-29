module

public import PrismProofs.SteinitzPrism.FanWeights

@[expose] public section

/-! Index the triangles by the facet and the directed edge. We retain
zero triangles because a face or an edge can collapse in a limit. -/
namespace SteinitzPrism.Mesh.Closure.Tiling
noncomputable section
open SphereProof
variable {n : ℕ} {d : Trace n} {P : Planes n} {x y z u v : Vec3} {hn : 3 ≤ n}

abbrev Tile (n : ℕ) := Σ j : Face n, Fin (deg j)
abbrev base (hn : 3 ≤ n) (d : Trace n) (t : Tile n) :=
  rimPoints d.2.2 t.1 (start hn t.1)
abbrev firstEnd (d : Trace n) (t : Tile n) := rimPoints d.2.2 t.1 t.2
abbrev lastEnd (d : Trace n) (t : Tile n) := rimPoints d.2.2 t.1 (walk t.1 t.2)
def solid (hn : 3 ≤ n) (d : Trace n) (z : Vec3) (t : Tile n) :=
  cone z (base hn d t) (firstEnd d t) (lastEnd d t)
def triangle (hn : 3 ≤ n) (d : Trace n) (t : Tile n) :=
  blend (base hn d t) (firstEnd d t) (lastEnd d t)
def jacobian (hn : 3 ≤ n) (d : Trace n) (z : Vec3) (t : Tile n) :=
  det3 (base hn d t-z) (firstEnd d t-z) (lastEnd d t-z)
def twiceArea (hn : 3 ≤ n) (d : Trace n) (t : Tile n) :=
  det3 (d.1 t.1) (firstEnd d t-base hn d t) (lastEnd d t-firstEnd d t)
def center (d : Trace n) (z : Vec3) := ∀ j, dot3 (d.1 j) z < d.2.1 j

theorem twice_data (P : Planes n) (hn : 3 ≤ n) (j : Face n) (i : Fin (deg j)) :
    twiceArea hn (data P) ⟨j,i⟩ = fan P j (point P j (start hn j)) i := rfl

theorem rim_dot (w : Weak d) (j : Face n) (i : Fin (deg j)) :
    dot3 (d.1 j) (rimPoints d.2.2 j i) = d.2.1 j :=
  w.tight _ _ _ (at_face j i)

theorem rim_bound (w : Weak d) (j : Face n) (i : Fin (deg j)) (k : Face n) :
    dot3 (d.1 k) (rimPoints d.2.2 j i) ≤ d.2.1 k := w.feasible _ _ k

theorem jacobian_eq (w : Weak d) (z : Vec3) (t : Tile n) :
    jacobian hn d z t = (d.2.1 t.1-dot3 (d.1 t.1) z) * twiceArea hn d t :=
  cone_det _ _ _ _ _ _ (w.unit _) (rim_dot w _ _) (rim_dot w _ _) (rim_dot w _ _)

theorem face_dot (w : Weak d) (t : Tile n) (u : Vec3) :
    dot3 (d.1 t.1) (triangle hn d t u) = total u * d.2.1 t.1 :=
  blend_on (rim_dot w _ _) (rim_dot w _ _) (rim_dot w _ _) _

theorem solid_dot (w : Weak d) (z : Vec3) (t : Tile n) (u : Vec3) :
    dot3 (d.1 t.1) (solid hn d z t u) =
      (1-total u)*dot3 (d.1 t.1) z + total u * d.2.1 t.1 :=
  cone_on (rim_dot w _ _) (rim_dot w _ _) (rim_dot w _ _) _ _

theorem solid_bound (w : Weak d) (z : Vec3) (t : Tile n) (hu : nonneg u) (j : Face n) :
    dot3 (d.1 j) (solid hn d z t u) ≤ (1-total u)*dot3 (d.1 j) z + total u * d.2.1 j := by
  rw [solid,dot_cone]
  exact add_le_add le_rfl (blend_bound hu (rim_bound w _ _ _) (rim_bound w _ _ _) (rim_bound w _ _ _))

theorem positive.weak (h : positive u) : nonneg u := ⟨h.1.le,h.2.1.le,h.2.2.le⟩

theorem same_weight_le (w : Weak d) (hz : center d z) {s t : Tile n} (hv : positive v)
    (he : solid hn d z s u = solid hn d z t v) : total u ≤ total v := by
  have hb := solid_bound (hn:=hn) w z t hv.weak s.1
  rw [← he,solid_dot w] at hb
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (hz s.1))
  linarith only [hb]

theorem same_weight (w : Weak d) (hz : center d z) {s t : Tile n}
    (hu : positive u) (hv : positive v)
    (he : solid hn d z s u = solid hn d z t v) : total u = total v :=
  le_antisymm (same_weight_le w hz hv he) (same_weight_le w hz hu he.symm)

theorem same_plane (hp : OpenPrism P) (hz : center (data P) z) {s t : Tile n}
    (hu : positive u) (hv : positive v) (ht : 0 < twiceArea hn (data P) t)
    (he : solid hn (data P) z s u = solid hn (data P) z t v) : s.1 = t.1 := by
  have w := weak_of_open hp
  have h0 := solid_dot (hn:=hn) w z s u
  rw [he,solid,dot_cone,same_weight w hz hu hv he] at h0
  obtain ⟨ha,hb,hc⟩ := blend_tight hv (rim_bound w _ _ _) (rim_bound w _ _ _)
    (rim_bound w _ _ _) (add_left_cancel h0)
  by_contra hne
  obtain ⟨y,hy,hs⟩ := single_active hp t.1
  obtain ⟨r,hr,heq⟩ := in_plane (w.unit _) (rim_dot w _ _) (rim_dot w _ _)
    (rim_dot w _ _) ht hy.2
  have ha' := blend_on ha hb hc r
  rw [hr,one_mul,← heq] at ha'
  exact (hs s.1 hne).ne ha'

end
end SteinitzPrism.Mesh.Closure.Tiling
