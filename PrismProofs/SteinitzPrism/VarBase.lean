module

public import PrismProofs.SteinitzPrism.MeshData

@[expose] public section

/-! Basic facts for the raw variation of the open prism type:
`quotient = 9 * surface` for tangent planes, the rational unit-normal curve,
openness of `OpenPrism` along it, and the resulting local minimum. -/
namespace SteinitzPrism.Mesh
noncomputable section
open Finset Filter Topology

variable {n : ℕ}

theorem volume_tangent (P : Planes n) (hT : Tangent P) : volume P = surface P / 3 := by
  have hT' : ∀ j, P.level j = 1 := hT
  unfold volume surface
  simp only [hT', one_mul]

theorem quotient_tangent (P : Planes n) (hT : Tangent P) : quotient P = 9 * surface P := by
  unfold quotient
  rw [volume_tangent P hT]
  by_cases h : surface P = 0
  · simp [h]
  · field_simp
    ring

/-- Rational unit-normal curve with velocity `v` and acceleration `-|v|^2 N` at `0`. -/
def bend (N v : Vec3) (t : ℝ) : Vec3 :=
  (1 + t ^ 2 * dot3 v v / 4)⁻¹ • ((1 - t ^ 2 * dot3 v v / 4) • N + t • v)

def curve (P : Planes n) (v : Face n → Vec3) (t : ℝ) : Planes n where
  normal j := bend (P.normal j) (v j) t
  level _ := 1

theorem dot3_self_nonneg (v : Vec3) : 0 ≤ dot3 v v := by
  unfold dot3
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem bend_den_pos (v : Vec3) (t : ℝ) : 0 < 1 + t ^ 2 * dot3 v v / 4 := by
  have := dot3_self_nonneg v
  positivity

theorem bend_zero (N v : Vec3) : bend N v 0 = N := by
  unfold bend
  simp

theorem bend_unit (N v : Vec3) (t : ℝ) (hN : dot3 N N = 1) (hv : dot3 v N = 0) :
    dot3 (bend N v t) (bend N v t) = 1 := by
  have hd := (bend_den_pos v t).ne'
  obtain ⟨N1, N2, N3⟩ := N
  obtain ⟨v1, v2, v3⟩ := v
  simp only [bend, dot3, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hN hv hd ⊢
  have hw : ((1 - t ^ 2 * (v1 * v1 + v2 * v2 + v3 * v3) / 4) * N1 + t * v1) ^ 2 +
      ((1 - t ^ 2 * (v1 * v1 + v2 * v2 + v3 * v3) / 4) * N2 + t * v2) ^ 2 +
      ((1 - t ^ 2 * (v1 * v1 + v2 * v2 + v3 * v3) / 4) * N3 + t * v3) ^ 2 =
      (1 + t ^ 2 * (v1 * v1 + v2 * v2 + v3 * v3) / 4) ^ 2 := by
    linear_combination (1 - t ^ 2 * (v1 * v1 + v2 * v2 + v3 * v3) / 4) ^ 2 * hN +
      2 * t * (1 - t ^ 2 * (v1 * v1 + v2 * v2 + v3 * v3) / 4) * hv
  calc _ = ((1 + t ^ 2 * (v1 * v1 + v2 * v2 + v3 * v3) / 4)⁻¹) ^ 2 *
        (((1 - t ^ 2 * (v1 * v1 + v2 * v2 + v3 * v3) / 4) * N1 + t * v1) ^ 2 +
        ((1 - t ^ 2 * (v1 * v1 + v2 * v2 + v3 * v3) / 4) * N2 + t * v2) ^ 2 +
        ((1 - t ^ 2 * (v1 * v1 + v2 * v2 + v3 * v3) / 4) * N3 + t * v3) ^ 2) := by ring
    _ = 1 := by rw [hw]; field_simp

theorem curve_zero (P : Planes n) (v : Face n → Vec3) (hT : Tangent P) : curve P v 0 = P := by
  cases P with
  | mk normal level =>
    simp only [curve, bend_zero]
    congr
    funext j
    exact (hT j).symm

theorem continuous_bend (N v : Vec3) : Continuous (bend N v) := by
  have hd : ∀ t : ℝ, 1 + t ^ 2 * dot3 v v / 4 ≠ 0 := fun t => (bend_den_pos v t).ne'
  unfold bend
  exact ((continuous_const.add ((continuous_pow 2).mul continuous_const |>.div_const _)).inv₀ hd).smul
    (((continuous_const.sub ((continuous_pow 2).mul continuous_const |>.div_const _)).smul
      continuous_const).add (continuous_id.smul continuous_const))

theorem continuous_dot3 {f g : ℝ → Vec3} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => dot3 (f t) (g t) := by
  unfold dot3
  fun_prop

theorem continuous_cross3 {f g : ℝ → Vec3} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => cross3 (f t) (g t) := by
  unfold cross3
  fun_prop

theorem continuous_det3 {f g h : ℝ → Vec3} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun t => det3 (f t) (g t) (h t) := by
  unfold det3
  exact continuous_dot3 hf (continuous_cross3 hg hh)

theorem continuousAt_meet {a b c : ℝ → Vec3} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (t₀ : ℝ) (h0 : det3 (a t₀) (b t₀) (c t₀) ≠ 0) :
    ContinuousAt (fun t => meet (a t) (b t) (c t) 1 1 1) t₀ := by
  unfold meet
  have hdet := continuous_det3 ha hb hc
  refine ContinuousAt.smul (hdet.continuousAt.inv₀ h0) ?_
  simp only [one_smul]
  exact ((continuous_cross3 hb hc).add (continuous_cross3 hc ha) |>.add
    (continuous_cross3 ha hb)).continuousAt

theorem curve_vertex (P : Planes n) (v : Face n → Vec3) (t : ℝ) (s : Bool) (i : Fin n) :
    vertex (curve P v t) s i =
      meet (bend (P.normal (cap s)) (v (cap s)) t) (bend (P.normal (side i)) (v (side i)) t)
        (bend (P.normal (side (succ i))) (v (side (succ i))) t) 1 1 1 := rfl

/-- `OpenPrism` is open along the curve: its finitely many strict inequalities persist. -/
theorem curve_open (P : Planes n) (v : Face n → Vec3) (hT : Tangent P) (hP : OpenPrism P)
    (hv : ∀ j, dot3 (v j) (P.normal j) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), OpenPrism (curve P v t) := by
  have horient : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (s : Bool) (i : Fin n),
      0 < (if s then (1 : ℝ) else -1) * det3 ((curve P v t).normal (cap s))
        ((curve P v t).normal (side i)) ((curve P v t).normal (side (succ i))) := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro i
    have hc : Continuous fun t => (if s then (1 : ℝ) else -1) * det3 ((curve P v t).normal (cap s))
        ((curve P v t).normal (side i)) ((curve P v t).normal (side (succ i))) :=
      continuous_const.mul (continuous_det3 (continuous_bend _ _) (continuous_bend _ _)
        (continuous_bend _ _))
    have h0 := hP.orient s i
    rw [← curve_zero P v hT] at h0
    exact continuousAt_const.eventually_lt hc.continuousAt h0
  have hstrict : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (s : Bool) (i : Fin n) (j : Face n), ¬ incident s i j →
      dot3 ((curve P v t).normal j) (vertex (curve P v t) s i) < (curve P v t).level j := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro i; rw [eventually_all]; intro j
    by_cases hij : incident s i j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · have hdet : det3 (P.normal (cap s)) (P.normal (side i)) (P.normal (side (succ i))) ≠ 0 := by
        intro h0; have := hP.orient s i; rw [h0, mul_zero] at this; exact lt_irrefl _ this
      have hm : ContinuousAt (fun t => vertex (curve P v t) s i) 0 := by
        simp only [curve_vertex]
        refine continuousAt_meet (continuous_bend _ _) (continuous_bend _ _) (continuous_bend _ _) 0 ?_
        simpa only [bend_zero] using hdet
      have hc : ContinuousAt (fun t => dot3 ((curve P v t).normal j) (vertex (curve P v t) s i)) 0 := by
        unfold dot3
        have h1 := (continuous_bend (P.normal j) (v j)).continuousAt (x := (0 : ℝ))
        have hm1 := hm
        simp only [curve]
        exact ((h1.fst.mul hm1.fst).add (h1.snd.fst.mul hm1.snd.fst)).add (h1.snd.snd.mul hm1.snd.snd)
      have h0 := hP.strict s i j hij
      rw [← curve_zero P v hT] at h0
      have h1 := hc.eventually_lt continuousAt_const h0
      filter_upwards [h1] with t ht _
      simpa [curve] using ht
  filter_upwards [horient, hstrict] with t h1 h2
  exact { hn := hP.hn
          unit := fun j => bend_unit _ _ t (hP.unit j) (hv j)
          orient := h1
          strict := h2 }

/-- A tangent minimum gives a local minimum of `surface` along every tangent curve. -/
theorem curve_localMin (P : Planes n) (v : Face n → Vec3) (hM : Minimum P) (hT : Tangent P)
    (hv : ∀ j, dot3 (v j) (P.normal j) = 0) :
    IsLocalMin (fun t => surface (curve P v t)) 0 := by
  have hT' : ∀ t, Tangent (curve P v t) := fun t j => rfl
  filter_upwards [curve_open P v hT hM.1 hv] with t ht
  have h := hM.2 _ ht
  rw [quotient_tangent P hT, quotient_tangent _ (hT' t)] at h
  simp only [curve_zero P v hT]
  linarith

end
end SteinitzPrism.Mesh
