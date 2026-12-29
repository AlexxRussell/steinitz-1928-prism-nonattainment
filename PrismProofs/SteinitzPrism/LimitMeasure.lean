module

public import PrismProofs.SteinitzPrism.LimitHull

@[expose] public section

/-! Area and volume of the limiting triangulation. No inverse of a
possibly singular matrix occurs in either expression. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Filter Topology Finset SphereProof
variable {n : ℕ} {d : Trace n} {q : ℕ → Planes n}

def volumeSum (d : Trace n) := (∑ j, d.2.1 j * patch d j)/3

theorem volumeSum_data (P : Planes n) : volumeSum (data P) = volume P := by
  simp only [volumeSum,patch_data,volume]
  rfl

theorem continuous_volumeSum : Continuous (volumeSum (n:=n)) := by
  apply Continuous.div_const
  apply continuous_finsetSum
  intro j _
  exact Continuous.mul (by fun_prop) (continuity_patch j)

theorem volume_limit (hv : ∀ k, volume (q k) = 1)
    (h : Tendsto (fun k => data (q k)) atTop (𝓝 d)) : volumeSum d = 1 :=
  limit_eq (g:=fun _ => 1) h continuous_volumeSum continuous_const
    (fun k => (volumeSum_data (q k)).trans (hv k))

theorem areaSum_pos (hv : volumeSum d = 1) (ha : ∀ j, 0 ≤ patch d j) : 0 < areaSum d := by
  by_contra! hn
  have hz : ∀ j, patch d j = 0 := by
    intro j
    exact le_antisymm ((single_le_sum (f:=patch d) (fun i _ => ha i) (mem_univ j)).trans hn) (ha j)
  simp [volumeSum,hz] at hv

theorem body_interior {z : Vec3} (hz : ∀ j, dot3 (d.1 j) z < d.2.1 j) :
    (_root_.interior (body (planes d))).Nonempty := by
  refine ⟨z,mem_interior_iff_mem_nhds.mpr ?_⟩
  have he : ∀ᶠ x in 𝓝 z, ∀ j, dot3 (d.1 j) x < d.2.1 j := by
    apply eventually_all.mpr
    intro j
    have hc : Continuous (fun x => dot3 (d.1 j) x) :=
      continuous_dot continuous_const continuous_id
    exact (hc.tendsto z).eventually_lt tendsto_const_nhds (hz j)
  exact he.mono (fun _ h j => (h j).le)

def triangularArea (d : Trace n) (j : Face n) (b i : Fin (deg j)) :=
  det3 (d.1 j) (rimPoints d.2.2 j i - rimPoints d.2.2 j b)
    (edge (walk j) (rimPoints d.2.2 j) i) / 2

theorem triangular_limit (ho : ∀ k, OpenPrism (q k))
    (h : Tendsto (fun k => data (q k)) atTop (𝓝 d))
    (j : Face n) (b i : Fin (deg j)) : 0 ≤ triangularArea d j b i := by
  refine limit_le (f:=fun _ => 0) (g:=fun e => triangularArea e j b i) h continuous_const ?_ ?_
  · simp only [triangularArea,edge,rimPoints,det3,cross3,dot3,Prod.fst_sub,Prod.snd_sub]
    fun_prop
  · intro k
    have hb : On (q k) j (point (q k) j b) := ⟨vertex_inside (ho k) _ _,X_face (ho k) _ _ _⟩
    exact div_nonneg (fan_pos (ho k) hb i) (by norm_num)

theorem triangular_total (d : Trace n) (j : Face n) (b : Fin (deg j)) :
    ∑ i, triangularArea d j b i = patch d j := by
  have he := mix_const (d.1 j) (walk j) (rimPoints d.2.2 j b) (rimPoints d.2.2 j)
  simp only [mix] at he
  simp only [triangularArea,patch,mix,d_sub,sub_div,sum_sub_distrib,he,sub_zero]

end
end SteinitzPrism.Mesh.Closure
