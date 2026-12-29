module

public import PrismProofs.SteinitzPrism.FanSeparation
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-! Coverage by closed tetrahedra is stable under limits of the corner
coordinates. The coefficients range over one fixed compact simplex. -/
namespace SteinitzPrism.Mesh.Closure.Tiling
noncomputable section
open SphereProof Filter Topology Metric
variable {n : ℕ} {P : Planes n} {d : Trace n} {hn : 3 ≤ n}
  {x y z u : Vec3} {p : ℕ → Planes n}

def weights : Set Vec3 := {u | nonneg u ∧ total u ≤ 1}

theorem weights_compact : IsCompact weights := by
  apply (isCompact_closedBall (0 : Vec3) 1).of_isClosed_subset
  · change IsClosed {u : Vec3 | (0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2) ∧ total u ≤ 1}
    refine IsClosed.and ?_ (isClosed_le (show Continuous total by unfold total; fun_prop)
      continuous_const)
    exact (isClosed_le continuous_const (by fun_prop : Continuous (fun u : Vec3 => u.1))).and
      ((isClosed_le continuous_const (by fun_prop : Continuous (fun u : Vec3 => u.2.1))).and
       (isClosed_le continuous_const (by fun_prop : Continuous (fun u : Vec3 => u.2.2))))
  · rintro u ⟨⟨h₁,h₂,h₃⟩,ht⟩
    rw [mem_closedBall,dist_zero_right]
    apply norm_small
    unfold total at ht
    rw [Small,abs_of_nonneg h₁,abs_of_nonneg h₂,abs_of_nonneg h₃]
    exact ⟨by linarith,by linarith,by linarith⟩

def covered (hn : 3 ≤ n) (z : Vec3) (d : Trace n) (x : Vec3) :=
  ∃ (t : Tile n) (u : Vec3), u ∈ weights ∧ x = solid hn d z t u

theorem covered_closed (hn : 3 ≤ n) (z : Vec3) :
    IsClosed {q : Trace n × Vec3 | covered hn z q.1 q.2} := by
  let : CompactSpace (↥weights) := isCompact_iff_compactSpace.mp weights_compact
  let C (t : Tile n) := {r : (Trace n × Vec3) × (↥weights) |
      r.1.2 = solid hn r.1.1 z t r.2.val}
  have hc (t : Tile n) : IsClosed (C t) := by
    apply isClosed_eq (continuous_snd.comp continuous_fst)
    unfold solid cone blend base firstEnd lastEnd rimPoints
    fun_prop
  have he : {q : Trace n × Vec3 | covered hn z q.1 q.2} = ⋃ t : Tile n, Prod.fst '' C t := by
    ext q
    constructor
    · rintro ⟨t,u,hu,hx⟩
      exact Set.mem_iUnion.mpr ⟨t,⟨q,⟨u,hu⟩⟩,hx,rfl⟩
    · intro h
      obtain ⟨t,⟨q',u⟩,he',rfl⟩ := Set.mem_iUnion.mp h
      exact ⟨t,u.val,u.property,he'⟩
  rw [he]
  exact isClosed_iUnion_of_finite (fun t => isClosedMap_fst_of_compactSpace _ (hc t))

theorem radial (a b c z u : Vec3) (hu : total u = 1) (r : ℝ) :
    cone z a b c (r • u) = z + r • (blend a b c u - z) := by
  rw [← cone_face hu z a b c]
  simp only [cone,add_sub_cancel_left,blend,smul_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul]

theorem ray_weights {r : ℝ} (hr : 0 ≤ r) (hu : nonneg u) (ht : total u = 1) :
    (1+r)⁻¹ • u ∈ weights := by
  have hp : 0 ≤ (1+r)⁻¹ := by positivity
  refine ⟨⟨mul_nonneg hp hu.1,mul_nonneg hp hu.2.1,mul_nonneg hp hu.2.2⟩,?_⟩
  have hi : (1+r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  simp only [total,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_add]
  change (1+r)⁻¹ * total u ≤ 1
  rwa [ht,mul_one]

theorem cover_open (hp : OpenPrism P) (hx : Inside P x) (z : Vec3) :
    covered hn z (data P) x := by
  by_cases he : x = z
  · refine ⟨⟨cap true,start hn (cap true)⟩,0,?_,?_⟩
    · simp [weights,nonneg,total]
    · simp [solid,cone,blend,he]
  obtain ⟨j,r,hr,hy⟩ := cast_ray hp (sub_ne_zero.mpr he) hx
  obtain ⟨i,u,_,hu,ht,hy'⟩ := face_cover hp hy (start hn j)
  refine ⟨⟨j,i⟩,(1+r)⁻¹ • u,ray_weights hr hu ht,?_⟩
  change x = cone z (point P j (start hn j)) (point P j i) (point P j (walk j i)) ((1+r)⁻¹ • u)
  rw [radial _ _ _ _ _ ht,← hy']
  have hx' : x+r • (x-z)-z = (1+r) • (x-z) := by rw [add_smul,one_smul]; abel
  rw [hx',inv_smul_smul₀ (by positivity : 1+r ≠ 0),add_sub_cancel]

theorem cover_strict (ho : ∀ k, OpenPrism (p k))
    (h : Tendsto (fun k => data (p k)) atTop (𝓝 d)) (z : Vec3) (hx : center d x) :
    covered hn z d x := by
  have ht : Tendsto (fun k => (data (p k),x)) atTop (𝓝 (d,x)) :=
    h.prodMk_nhds tendsto_const_nhds
  apply (covered_closed hn z).mem_of_tendsto ht
  filter_upwards [h.eventually (stable_center hx)] with k hk
  exact cover_open (ho k) (fun j => (hk j).le) z

theorem cover_limit (ho : ∀ k, OpenPrism (p k))
    (h : Tendsto (fun k => data (p k)) atTop (𝓝 d)) (hz : center d z)
    (hx : x ∈ body (planes d)) : covered hn z d x := by
  let y : ℝ → Vec3 := fun t => (1-t) • x + t • z
  have hy : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hc : Continuous y := by unfold y; fun_prop
    simpa [ContinuousWithinAt,y] using hc.continuousWithinAt (s:=Set.Ioi 0) (x:=0)
  have ht : Tendsto (fun t => (d,y t)) (𝓝[>] (0 : ℝ)) (𝓝 (d,x)) :=
    tendsto_const_nhds.prodMk_nhds hy
  apply (covered_closed hn z).mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with t h₀ h₁
  apply cover_strict ho h
  intro j
  have h0 : 0 < t := h₀
  have h1 : t < 1 := h₁
  change dot3 (d.1 j) ((1-t) • x + t • z) < d.2.1 j
  rw [dot_add,dot_smul,dot_smul]
  have a : dot3 (d.1 j) x ≤ d.2.1 j := hx j
  exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h1.le))
    (mul_lt_mul_of_pos_left (hz j) h0)).trans_eq (by ring)

end
end SteinitzPrism.Mesh.Closure.Tiling
