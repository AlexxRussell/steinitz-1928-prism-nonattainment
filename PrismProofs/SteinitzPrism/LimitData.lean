module

public import PrismProofs.SteinitzPrism.LimitSize
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.IsLUB

@[expose] public section

/-! We retain the corners in the limit, since intersecting three planes
need not be continuous when the normals become dependent. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Finset SphereProof
variable {n : ℕ} {P : Planes n}

abbrev Trace (n : ℕ) := (Face n → Vec3) × (Face n → ℝ) × (Bool → Fin n → Vec3)
def data (P : Planes n) : Trace n := (P.normal,P.level,vertex P)
def planes (d : Trace n) : Planes n := ⟨d.1,d.2.1⟩
def patch (d : Trace n) (j : Face n) :=
  mix (d.1 j) (walk j) (rimPoints d.2.2 j) (rimPoints d.2.2 j)
def areaSum (d : Trace n) := ∑ j, patch d j

theorem patch_data (P : Planes n) (j : Face n) : patch (data P) j = area P j :=
  B_area P P.level j

theorem areaSum_data (P : Planes n) : areaSum (data P) = surface P := by
  simp only [areaSum,patch_data,surface]

theorem norm_small {x : Vec3} {K : ℝ} (hx : Small x K) : ‖x‖ ≤ K := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  exact hx

theorem data_bound (h : OpenPrism P) (h0 : Inside P 0) (hv : volume P = 1)
    {A : ℝ} (hs : surface P ≤ A) : ‖data P‖ ≤ 1 + 3 * bound n A := by
  have hn := bound_nonneg n A
  have hn' : 0 ≤ 1 + 3 * bound n A := by positivity
  have hx (s : Bool) (i : Fin n) : Small (vertex P s i) (bound n A) := by
    simpa only [sub_zero] using diameter_bound h hv hs h0 s i
  simp only [data,Prod.norm_def,max_le_iff]
  simp only [pi_norm_le_iff_of_nonneg hn']
  refine ⟨fun j => (norm_small (small_of_unit (h.unit j))).trans (by linarith),?_,
    fun s i => (norm_small (hx s i)).trans (by linarith)⟩
  intro j
  let k := start h.hn j
  have hl : |dot3 (P.normal j) (point P j k)| ≤ 3*1*bound n A :=
    (small_of_unit (h.unit j)).dot (hx _ _)
  change |dot3 (P.normal j) (X P j P.level k)| ≤ _ at hl
  rw [X_face h] at hl
  rw [Real.norm_eq_abs]
  linarith only [hl]

theorem continuity_patch (j : Face n) : Continuous (fun d : Trace n => patch d j) := by
  unfold patch mix
  apply continuous_finsetSum
  intro i _
  simp only [edge,det3,dot3,cross3,rimPoints,Prod.fst_sub,Prod.snd_sub]
  fun_prop

theorem continuity_area : Continuous (areaSum (n:=n)) :=
  continuous_finsetSum _ (fun i _ => continuity_patch i)

theorem continuity_content (hn : 3 ≤ n) (z : Vec3) :
    Continuous (fun d : Trace n => signedContent hn d.2.2 z) := by
  unfold signedContent
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetSum
  intro i _
  simp only [det3,dot3,cross3,rimPoints,Prod.fst_sub,Prod.snd_sub]
  fun_prop

end
end SteinitzPrism.Mesh.Closure
