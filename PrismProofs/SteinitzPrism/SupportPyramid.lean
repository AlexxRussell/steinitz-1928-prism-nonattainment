module

public import PrismProofs.SteinitzPrism.LebesgueBody

@[expose] public section

/-! An intrinsic surface formula for convex polytopes. For a unit supporting
plane, a face of area A and distance h from z spans a pyramid of volume
A h / 3. Lower-dimensional contacts contribute zero. -/
namespace SteinitzPrism.Mesh.Closure.Tiling
noncomputable section
open MeasureTheory SphereProof Filter Topology
attribute [local instance] haar3

abbrev Plane := Vec3 × ℝ
def SupportsBody (K : Set Vec3) (p : Plane) : Prop :=
  dot3 p.1 p.1 = 1 ∧ (∀ x ∈ K, dot3 p.1 x ≤ p.2) ∧ ∃ x ∈ K, dot3 p.1 x = p.2
def height (p : Plane) (z : Vec3) : ℝ := p.2 - dot3 p.1 z
def pyramidSet (K : Set Vec3) (z : Vec3) (p : Plane) : Set Vec3 :=
  {x | ∃ (y : Vec3) (r : ℝ), y ∈ K ∧ dot3 p.1 y = p.2 ∧ 0 ≤ r ∧ r ≤ 1 ∧ x = z + r • (y-z)}

open Classical in
def faceMeasure (K : Set Vec3) (z : Vec3) (p : Plane) : ℝ :=
  if SupportsBody K p then 3 * lebesgue.real (pyramidSet K z p) / height p z else 0

def pyramidArea (K : Set Vec3) (z : Vec3) := ∑' p : Plane, faceMeasure K z p

open Classical in
def surfaceArea (K : Set Vec3) :=
  if h : (_root_.interior K).Nonempty then pyramidArea K h.choose else 0

def bodyQuotient (K : Set Vec3) := surfaceArea K ^ 3 / lebesgue.real K ^ 2

variable {K : Set Vec3} {p q : Plane} {z x : Vec3}

theorem SupportsBody.positive_height (hp : SupportsBody K p) (hz : z ∈ _root_.interior K) :
    0 < height p z := by
  let f : ℝ → Vec3 := fun r => z + r • p.1
  have h : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f,ContinuousWithinAt] using hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ∈ K := h.eventually (mem_interior_iff_mem_nhds.mp hz)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hf⟩ := (hpos.and he).exists
  have ha := hp.2.1 _ hf
  rw [show f r = z + r • p.1 from rfl,dot_add,dot_smul,hp.1,mul_one] at ha
  exact sub_pos.mpr ((lt_add_of_pos_right _ hr).trans_le ha)

theorem pyramid_subset (hc : Convex ℝ K) (hz : z ∈ K) : pyramidSet K z p ⊆ K := by
  rintro _ ⟨y,r,hy,_,hr,h1,rfl⟩
  have he : z + r • (y-z) = (1-r) • z + r • y := by
    rw [smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  exact hc hz hy (sub_nonneg.mpr h1) hr (by ring)

theorem pyramid_compact (hc : IsCompact K) (z : Vec3) (p : Plane) :
    IsCompact (pyramidSet K z p) := by
  let F := K ∩ {x | dot3 p.1 x = p.2}
  have hf : IsCompact F := hc.inter_right (isClosed_eq
    (continuous_dot continuous_const continuous_id) continuous_const)
  let f := fun a : Vec3 × ℝ => z + a.2 • (a.1-z)
  have he : pyramidSet K z p = f '' (F ×ˢ Set.Icc 0 1) := by
    ext x
    constructor
    · rintro ⟨y,r,hy,hh,hr,h1,rfl⟩
      exact ⟨(y,r),⟨⟨hy,hh⟩,hr,h1⟩,rfl⟩
    · rintro ⟨⟨y,r⟩,⟨⟨hy,hh⟩,hr,h1⟩,rfl⟩
      exact ⟨y,r,hy,hh,hr,h1,rfl⟩
  rw [he]
  exact (hf.prod isCompact_Icc).image (by unfold f; fun_prop)

def pressure (p : Plane) (z : Vec3) : Vec3 →ₗ[ℝ] ℝ where
  toFun x := dot3 p.1 x / height p z
  map_add' a b := by rw [dot_add,add_div]
  map_smul' r a := by simp [dot_smul,mul_div_assoc]

theorem pressure_apply (p : Plane) (z x : Vec3) : pressure p z x = dot3 p.1 x / height p z := rfl

theorem pressure_lt (hp : SupportsBody K p) (hq : SupportsBody K q)
    (hz : z ∈ _root_.interior K) (he : pressure p z = pressure q z) (hne : p.1 ≠ q.1) :
    height q z < height p z := by
  have h := DFunLike.congr_fun he p.1
  rw [pressure_apply,pressure_apply,hp.1,div_eq_div_iff (hp.positive_height hz).ne'
    (hq.positive_height hz).ne',one_mul] at h
  exact h.trans_lt (mul_lt_of_lt_one_left (hp.positive_height hz)
    (unit_strict hq.1 hp.1 (Ne.symm hne)))

theorem pressure_inj (hp : SupportsBody K p) (hq : SupportsBody K q)
    (hz : z ∈ _root_.interior K) (he : pressure p z = pressure q z) : p = q := by
  have hn : p.1 = q.1 := by
    by_contra hn
    exact (pressure_lt hp hq hz he hn).not_ge (pressure_lt hq hp hz he.symm (Ne.symm hn)).le
  obtain ⟨a,ha,ha'⟩ := hp.2.2
  obtain ⟨b,hb,hb'⟩ := hq.2.2
  exact Prod.ext hn (le_antisymm
    (ha'.symm.trans_le (by rw [hn]; exact hq.2.1 a ha))
    (hb'.symm.trans_le (by rw [← hn]; exact hp.2.1 b hb)))

theorem pressure_max (hp : SupportsBody K p) (hq : SupportsBody K q)
    (hz : z ∈ _root_.interior K) (hx : x ∈ pyramidSet K z p) :
    pressure q z (x-z) ≤ pressure p z (x-z) := by
  obtain ⟨y,r,hy,hh,hr,_,rfl⟩ := hx
  rw [add_sub_cancel_left,pressure_apply,pressure_apply,dot_smul,dot_smul,dot_sub,dot_sub,hh,
    ← height,mul_div_cancel_right₀ _ (hp.positive_height hz).ne']
  exact (div_le_iff₀ (hq.positive_height hz)).mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub (hq.2.1 y hy) le_rfl) hr)

theorem pyramid_disjoint (hp : SupportsBody K p) (hq : SupportsBody K q)
    (hz : z ∈ _root_.interior K) (hne : p ≠ q) :
    AEDisjoint lebesgue (pyramidSet K z p) (pyramidSet K z q) := by
  let L := pressure p z - pressure q z
  have hk : LinearMap.ker L ≠ ⊤ := by
    intro hk
    exact hne (pressure_inj hp hq hz (sub_eq_zero.mp (LinearMap.ker_eq_top.mp hk)))
  have h0 := Measure.addHaar_submodule lebesgue _ hk
  rw [← measure_preimage_add lebesgue (-z)] at h0
  apply measure_mono_null _ h0
  intro x hx
  change L (-z+x) = 0
  rw [show -z+x = x-z from by abel]
  exact sub_eq_zero.mpr (le_antisymm (pressure_max hq hp hz hx.2) (pressure_max hp hq hz hx.1))

end
end SteinitzPrism.Mesh.Closure.Tiling
