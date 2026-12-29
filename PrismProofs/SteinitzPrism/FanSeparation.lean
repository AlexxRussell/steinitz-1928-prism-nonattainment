module

public import PrismProofs.SteinitzPrism.FanCells

@[expose] public section

/-! Strictly positive cone coordinates distinguish both the facet and
the edge. Cramer's rule transports this property to limits. -/
namespace SteinitzPrism.Mesh.Closure.Tiling
noncomputable section
open SphereProof Filter Topology
variable {n : ℕ} {P : Planes n} {d : Trace n} {hn : 3 ≤ n}
  {u v z x : Vec3} {s t : Tile n} {j : Face n}

theorem other_edge (hp : OpenPrism P) (hu : positive u) {i k : Fin (deg j)}
    (h : i ≠ k) : 0 < u.2.1 * fan P j (point P j i) k +
      u.2.2 * fan P j (point P j (walk j i)) k := by
  by_cases hi : i = walk j k
  · subst i
    exact add_pos_of_nonneg_of_pos (mul_nonneg hu.2.1.le (fan_pos hp (on_rim hp j _) _))
      (mul_pos hu.2.2 (fan_strict hp (skip_ne hp.hn j k) (walk_disj hp.hn j _).1))
  exact add_pos_of_pos_of_nonneg (mul_pos hu.2.1 (fan_strict hp h hi))
    (mul_nonneg hu.2.2.le (fan_pos hp (on_rim hp j _) _))

theorem weight_strict (hp : OpenPrism P) (hu : positive u) {i k : Fin (deg j)}
    (h : i ≠ k) (ht : 0 < twiceArea hn (data P) ⟨j,k⟩) (hm : total u = total v)
    (he : solid hn (data P) z ⟨j,i⟩ u = solid hn (data P) z ⟨j,k⟩ v) :
    u.1 < v.1 := by
  let b := point P j (start hn j)
  change 0 < fan P j b k at ht
  change cone z b (point P j i) (point P j (walk j i)) u =
    cone z b (point P j k) (point P j (walk j k)) v at he
  have eq := congrArg (fun y => fan P j y k) he
  rw [fan_cone,fan_cone,hm,fan_self,fan_next] at eq
  apply lt_of_mul_lt_mul_right _ ht.le
  linarith only [eq,other_edge hp hu h]

theorem separate_open (hp : OpenPrism P) (hz : center (data P) z)
    (hs : 0 < twiceArea hn (data P) s) (ht : 0 < twiceArea hn (data P) t)
    (hu : positive u) (hv : positive v)
    (he : solid hn (data P) z s u = solid hn (data P) z t v) : s = t := by
  have hm := same_weight (weak_of_open hp) hz hu hv he
  have hf := same_plane hp hz hu hv ht he
  obtain ⟨j,i⟩ := s
  obtain ⟨j',k⟩ := t
  change j = j' at hf
  subst j'
  by_cases h : i = k
  · rw [h]
  exact ((weight_strict hp hu h ht hm he).not_ge
    (weight_strict hp hv (Ne.symm h) hs hm.symm he.symm).le).elim

def coords (hn : 3 ≤ n) (d : Trace n) (z x : Vec3) (t : Tile n) :=
  cramer (base hn d t-z) (firstEnd d t-z) (lastEnd d t-z) (x-z)

theorem recover_solid (h : 0 < jacobian hn d z t) (x : Vec3) :
    solid hn d z t (coords hn d z x t) = x := by
  rw [solid,cone,coords,blend_cramer h.ne',add_sub_cancel]

theorem recover_coords (h : 0 < jacobian hn d z t) (u : Vec3) :
    coords hn d z (solid hn d z t u) t = u := by
  rw [solid,cone,coords,add_sub_cancel_left,cramer_blend h.ne']

theorem stable_coords (h : 0 < jacobian hn d z t) (x : Vec3) :
    ContinuousAt (fun e => coords hn e z x t) d := by
  have hne := h.ne'
  unfold jacobian at hne
  unfold coords cramer
  refine ContinuousAt.prodMk (ContinuousAt.div ?_ ?_ hne)
    (ContinuousAt.prodMk (ContinuousAt.div ?_ ?_ hne) (ContinuousAt.div ?_ ?_ hne)) <;>
    simp only [det3,dot3,cross3,base,firstEnd,lastEnd,rimPoints,Prod.fst_sub,Prod.snd_sub] <;> fun_prop

theorem stable_positive {f : Trace n → Vec3} (hc : ContinuousAt f d) (hp : positive (f d)) :
    ∀ᶠ e in 𝓝 d, positive (f e) := by
  have h1 := (hc.fst).eventually (lt_mem_nhds hp.1)
  have h2 := (hc.snd.fst).eventually (lt_mem_nhds hp.2.1)
  have h3 := (hc.snd.snd).eventually (lt_mem_nhds hp.2.2)
  exact h1.and (h2.and h3)

theorem stable_center (h : center d z) : ∀ᶠ e in 𝓝 d, center e z := by
  apply eventually_all.mpr
  intro j
  have hc : Continuous (fun e : Trace n => dot3 (e.1 j) z) :=
    continuous_dot (by fun_prop) continuous_const
  exact (hc.tendsto d).eventually_lt
    ((show Continuous (fun e : Trace n => e.2.1 j) by fun_prop).tendsto d) (h j)

theorem stable_solid (h : 0 < jacobian hn d z t) (hu : positive u)
    (he : x = solid hn d z t u) :
    ∀ᶠ e in 𝓝 d, 0 < jacobian hn e z t ∧ positive (coords hn e z x t) := by
  have hc : Continuous (fun e : Trace n => jacobian hn e z t) := by
    simp only [jacobian,det3,dot3,cross3,base,firstEnd,lastEnd,rimPoints,Prod.fst_sub,Prod.snd_sub]
    fun_prop
  refine ((hc.tendsto d).eventually (lt_mem_nhds h)).and (stable_positive (stable_coords h x) ?_)
  rw [he,recover_coords h]
  exact hu

theorem jacobian_pos_iff (w : Weak d) (hz : center d z) (t : Tile n) :
    0 < jacobian hn d z t ↔ 0 < twiceArea hn d t := by
  rw [jacobian_eq w,mul_pos_iff_of_pos_left (sub_pos.mpr (hz _))]

def separated (hn : 3 ≤ n) (d : Trace n) (z : Vec3) :=
  ∀ s t u v, 0 < twiceArea hn d s → 0 < twiceArea hn d t → positive u → positive v →
    solid hn d z s u = solid hn d z t v → s = t

theorem separate_limit {p : ℕ → Planes n} (ho : ∀ k, OpenPrism (p k))
    (h : Tendsto (fun k => data (p k)) atTop (𝓝 d)) (hz : center d z) :
    separated hn d z := by
  intro s t u v hs ht hu hv he
  have w := weak_limit ho h
  have h1 := stable_solid ((jacobian_pos_iff w hz s).mpr hs) hu rfl
  have h2 := stable_solid ((jacobian_pos_iff w hz t).mpr ht) hv he
  obtain ⟨k,hk,⟨hjs,hus⟩,hjt,hvt⟩ :=
    (h.eventually ((stable_center hz).and (h1.and h2))).exists
  have wk := weak_of_open (ho k)
  exact separate_open (ho k) hk ((jacobian_pos_iff wk hk s).mp hjs)
    ((jacobian_pos_iff wk hk t).mp hjt) hus hvt
    ((recover_solid hjs _).trans (recover_solid hjt _).symm)

end
end SteinitzPrism.Mesh.Closure.Tiling
