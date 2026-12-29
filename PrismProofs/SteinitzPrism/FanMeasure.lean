module

public import PrismProofs.SteinitzPrism.FanBoundary

@[expose] public section

/-! Euclidean measurements of the triangulation. The right hand sides use
only corner coordinates and, for volume, the chosen interior point. -/
namespace SteinitzPrism.Mesh.Closure.Tiling
noncomputable section
open SphereProof Finset Filter Topology
variable {n : ℕ} {d : Trace n} {hn : 3 ≤ n} {p : ℕ → Planes n} {z : Vec3}

def triangleArea (hn : 3 ≤ n) (d : Trace n) (t : Tile n) : ℝ :=
  let v := cross3 (firstEnd d t-base hn d t) (lastEnd d t-base hn d t)
  Real.sqrt (dot3 v v) / 2

def tetrahedronVolume (hn : 3 ≤ n) (d : Trace n) (z : Vec3) (t : Tile n) :=
  |jacobian hn d z t| / 6

theorem norm_area {N a b c : Vec3} {r : ℝ} (hu : dot3 N N = 1)
    (ha : dot3 N a = r) (hb : dot3 N b = r) (hc : dot3 N c = r)
    (h : 0 ≤ det3 N (b-a) (c-b)) :
    let v := cross3 (b-a) (c-a)
    Real.sqrt (dot3 v v) = det3 N (b-a) (c-b) := by
  have ht : cross3 (b-a) (c-a) = cross3 (b-a) (c-b) := by
    ext <;> simp [cross3] <;> ring
  have h1 : dot3 N (b-a) = 0 := by rw [dot_sub,hb,ha,sub_self]
  have h2 : dot3 N (c-b) = 0 := by rw [dot_sub,hc,hb,sub_self]
  let v := cross3 (b-a) (c-b)
  have he : dot3 v v = (det3 N (b-a) (c-b)) ^ 2 := by
    change det3 v (b-a) (c-b) = _
    rw [← normal_det N v _ _ hu h2,h1,zero_mul,sub_zero,pow_two]
    rfl
  dsimp only
  rw [ht,he,Real.sqrt_sq h]

theorem triangle_eq (w : Weak d) {t : Tile n} (ha : 0 ≤ twiceArea hn d t) :
    triangleArea hn d t = twiceArea hn d t / 2 :=
  congrArg (fun r : ℝ => r/2) (norm_area (w.unit _) (rim_dot w _ _)
    (rim_dot w _ _) (rim_dot w _ _) ha)

theorem twice_nonneg (ho : ∀ k, OpenPrism (p k))
    (h : Tendsto (fun k => data (p k)) atTop (𝓝 d)) (t : Tile n) :
    0 ≤ twiceArea hn d t := by
  have ht : 0 ≤ twiceArea hn d t / 2 := triangular_limit ho h t.1 (start hn t.1) t.2
  linarith only [ht]

theorem area_formula (w : Weak d) (ha : ∀ t, 0 ≤ twiceArea hn d t) :
    ∑ t : Tile n, triangleArea hn d t = areaSum d := by
  rw [Fintype.sum_sigma,areaSum]
  refine sum_congr rfl fun j _ => ?_
  simp only [fun t => triangle_eq w (ha t)]
  exact triangular_total d j (start hn j)

theorem volume_formula (w : Weak d) (hz : center d z)
    (ha : ∀ t, 0 ≤ twiceArea hn d t) :
    ∑ t : Tile n, tetrahedronVolume hn d z t = signedContent hn d.2.2 z / 6 := by
  have hj (t : Tile n) : 0 ≤ jacobian hn d z t := by
    rw [jacobian_eq w]
    exact mul_nonneg (sub_pos.mpr (hz _)).le (ha t)
  simp only [tetrahedronVolume,fun t => abs_of_nonneg (hj t)]
  rw [← sum_div,Fintype.sum_sigma]
  rfl

theorem content_volume (ho : ∀ k, OpenPrism (p k))
    (h : Tendsto (fun k => data (p k)) atTop (𝓝 d)) (z : Vec3) :
    signedContent hn d.2.2 z = 6 * volumeSum d := by
  apply limit_eq h (continuity_content hn z) (continuous_const.mul continuous_volumeSum)
  intro k
  rw [Pi.mul_apply,volumeSum_data]
  exact content_eq (ho k) z

/-- An actual tiling of the closed solid and of its boundary. The
non-overlap assertions concern all positive barycentric coordinates. -/
structure Partition (d : Trace n) : Prop where
  weak : Weak d
  center_exists : ∃ z, center d z
  triangles : ∀ x, x ∈ frontier (hull d) ↔ onTriangle weak.hn d x
  solids : ∀ z, center d z → ∀ x, x ∈ hull d ↔ covered weak.hn z d x
  different : ∀ z, center d z → separated weak.hn d z
  faces : ∀ s t u v, 0 < triangleArea weak.hn d s → 0 < triangleArea weak.hn d t →
    positive u → positive v → total u = 1 → total v = 1 →
    triangle weak.hn d s u = triangle weak.hn d t v → s = t
  euclidean : ∑ t : Tile n, triangleArea weak.hn d t = areaSum d
  tetrahedra : ∀ z, center d z → ∑ t : Tile n, tetrahedronVolume weak.hn d z t = volumeSum d

theorem partition_limit (ho : ∀ k, OpenPrism (p k))
    (h : Tendsto (fun k => data (p k)) atTop (𝓝 d)) (hz : center d z) :
    Partition d := by
  have w := weak_limit ho h
  have ha := twice_nonneg (hn:=w.hn) ho h
  have he := limit_body ho h hz
  refine ⟨w,⟨z,hz⟩,?_,?_,fun _ hz' => separate_limit ho h hz',?_,area_formula w ha,?_⟩
  · intro x
    rw [← he]
    exact frontier_iff ho h hz
  · intro y hy x
    rw [← he]
    exact solid_iff ho h hy
  · intro s t u v hs ht hu hv hm hl eq
    rw [triangle_eq w (ha s)] at hs
    rw [triangle_eq w (ha t)] at ht
    exact triangle_unique (separate_limit ho h hz) (by linarith only [hs])
      (by linarith only [ht]) hu hv hm hl eq
  · intro y hy
    rw [volume_formula w hy ha,content_volume ho h]
    ring

theorem partition_open {P : Planes n} (hp : OpenPrism P) : Partition (data P) := by
  obtain ⟨z,hz⟩ := SphereProof.interior hp
  exact partition_limit (p:=fun _ => P) (fun _ => hp) tendsto_const_nhds
    (z:=z) (fun j => sub_pos.mp (hz j))

end
end SteinitzPrism.Mesh.Closure.Tiling
