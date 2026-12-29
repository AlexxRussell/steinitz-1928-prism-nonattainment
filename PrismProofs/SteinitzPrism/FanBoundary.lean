module

public import PrismProofs.SteinitzPrism.FanCover

@[expose] public section

/-! Passage from solid coverage to exact coverage of the topological
boundary. Every point with coefficient sum strictly below one is inside. -/
namespace SteinitzPrism.Mesh.Closure.Tiling
noncomputable section
open SphereProof Filter Topology
variable {n : ℕ} {d : Trace n} {hn : 3 ≤ n} {p : ℕ → Planes n}
  {x z u : Vec3} {t : Tile n}

theorem center_interior (hx : center d x) : x ∈ _root_.interior (body (planes d)) := by
  apply mem_interior_iff_mem_nhds.mpr
  have h : ∀ᶠ y in 𝓝 x, center d y := by
    apply eventually_all.mpr
    intro j
    have hc : Continuous (fun y => dot3 (d.1 j) y) := continuous_dot continuous_const continuous_id
    exact (hc.tendsto x).eventually_lt tendsto_const_nhds (hx j)
  exact h.mono (fun _ hy j => (hy j).le)

theorem interior_center (w : Weak d) (hx : x ∈ _root_.interior (body (planes d))) :
    center d x := by
  intro j
  let f : ℝ → Vec3 := fun r => x + r • d.1 j
  have h : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f,ContinuousWithinAt] using hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ∈ body (planes d) :=
    h.eventually (mem_interior_iff_mem_nhds.mp hx)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hf⟩ := (hpos.and he).exists
  have ha : dot3 (d.1 j) (x+r • d.1 j) ≤ d.2.1 j := hf j
  rw [dot_add,dot_smul,w.unit,mul_one] at ha
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (show 0 < r from hr)) ha

theorem cone_inside (w : Weak d) (hz : center d z) (hu : u ∈ weights) :
    solid hn d z t u ∈ body (planes d) := by
  intro j
  have ht : total u ≤ 1 := hu.2
  change dot3 (d.1 j) (solid hn d z t u) ≤ d.2.1 j
  refine (solid_bound w z t hu.1 j).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (hz j).le (sub_nonneg.mpr ht)) le_rfl).trans_eq
    (by ring)

theorem cone_strict (w : Weak d) (hz : center d z) (hu : nonneg u) (ht : total u < 1) :
    center d (solid hn d z t u) := by
  intro j
  refine (solid_bound w z t hu j).trans_lt ?_
  exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hz j) (sub_pos.mpr ht)) le_rfl).trans_eq
    (by ring)

theorem solid_iff (ho : ∀ k, OpenPrism (p k))
    (h : Tendsto (fun k => data (p k)) atTop (𝓝 d)) (hz : center d z) :
    x ∈ body (planes d) ↔ covered hn z d x := by
  refine ⟨fun hx => cover_limit ho h hz hx,?_⟩
  rintro ⟨t,u,hu,rfl⟩
  exact cone_inside (weak_limit ho h) hz hu

def onTriangle (hn : 3 ≤ n) (d : Trace n) (x : Vec3) :=
  ∃ t u, nonneg u ∧ total u = 1 ∧ x = triangle hn d t u

theorem triangle_on (w : Weak d) (hu : nonneg u) (ht : total u = 1) :
    triangle hn d t u ∈ frontier (body (planes d)) := by
  refine ⟨subset_closure ?_,?_⟩
  · intro j
    have h := blend_bound hu (rim_bound w t.1 (start hn t.1) j) (rim_bound w t.1 t.2 j)
      (rim_bound w t.1 (walk t.1 t.2) j)
    rw [ht,one_mul] at h
    exact h
  · intro hi
    have h := interior_center w hi t.1
    rw [face_dot w,ht,one_mul] at h
    exact (lt_irrefl _ h)

theorem frontier_iff (ho : ∀ k, OpenPrism (p k))
    (h : Tendsto (fun k => data (p k)) atTop (𝓝 d)) (hz : center d z) :
    x ∈ frontier (body (planes d)) ↔ onTriangle hn d x := by
  have hcl : IsClosed (body (planes d)) := by
    rw [limit_body ho h hz]
    exact (hull_compact d).isClosed
  have w := weak_limit ho h
  constructor
  · intro hx
    have hi := hx.1
    rw [hcl.closure_eq] at hi
    obtain ⟨t,u,hu,rfl⟩ := cover_limit (hn:=hn) ho h hz hi
    have ht : total u = 1 := le_antisymm hu.2 (le_of_not_gt (fun h' =>
      hx.2 (center_interior (cone_strict w hz hu.1 h'))))
    exact ⟨t,u,hu.1,ht,cone_face ht _ _ _ _⟩
  · rintro ⟨t,u,hu,ht,rfl⟩
    exact triangle_on w hu ht

theorem triangle_unique (hs : separated hn d z) {s t : Tile n} {u v : Vec3}
    (ha : 0 < twiceArea hn d s) (hb : 0 < twiceArea hn d t)
    (hu : positive u) (hv : positive v) (hm : total u = 1) (hl : total v = 1)
    (he : triangle hn d s u = triangle hn d t v) : s = t := by
  apply hs s t u v ha hb hu hv
  rw [solid,solid,cone_face hm,cone_face hl]
  exact he

end
end SteinitzPrism.Mesh.Closure.Tiling
