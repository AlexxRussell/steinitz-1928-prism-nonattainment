module

public import PrismProofs.SteinitzPrism.FluxTriangle

@[expose] public section

/-! Exact finite divergence identities for the raw oriented mesh.
The centroid equation is used only for the second identity. -/
namespace SteinitzPrism.Mesh.Flux
open Finset Basic
noncomputable section
variable {n : ℕ} {P : Planes n}

theorem side_area (N a b c d : Vec3) :
    volEdge N (c-a) (d-b) =
      volEdge N (b-a) (c-a) + volEdge N (c-a) (d-a) := by
  simp only [volEdge,det3,dot3,cross3,Prod.fst_sub,Prod.snd_sub]
  ring

theorem cap_flux (h : OpenPrism P) (ht : Tangent P)
    (v : Vec3) (p q : ℝ) (s : Bool) :
    measured v p q (P.normal (cap s)) (P.level (cap s)) (area P (cap s))
        (moment P (cap s)) = rim P (density v p q) (cap s) := by
  let r : Fin n := ⟨0,by have := h.hn; omega⟩
  let N := P.normal (cap s)
  let A := fun i => volEdge N (vertex P s i - N) (vertex P s (succ i) - N)
  let M := fun i => triMom N N (vertex P s i) (vertex P s (succ i))
  have area1 : area P (cap s) = spin s * ∑ i, A i := by
    rw [← Cap.area_eq P s r]
    simp only [Fan.edge,Cap.corners,Cap.axis,Cap.spin_edge,A,N,mul_sum]
  have mom1 : moment P (cap s) = spin s • ∑ i, M i := by
    change spin s • (∑ i, triMom N (P.level (cap s) • N) (vertex P s i)
      (vertex P s (succ i))) = _
    rw [ht,one_smul]
  have he (i : Fin n) :
      measured v p q N (P.level (cap s)) (A i) (M i) =
        perimeter (density v p q) N (vertex P s i) (vertex P s (succ i)) :=
    triangle v p q N _ N _ _ (h.unit _) ((h.unit _).trans (ht _).symm)
      (on_three h s i).1 (on_three h s (succ i)).1
  rw [area1,mom1,measure_sum]
  change spin s * ∑ i, measured v p q N (P.level (cap s)) (A i) (M i) =
    spin s * ringSum P (density v p q) s
  simp only [he]
  rw [cap_sum P _ (reverse_density v p q) s N r]

theorem lateral_on (h : OpenPrism P) (s : Bool) (i : Fin n) :
    dot3 (P.normal (side i)) (vertex P s (prev i)) = P.level (side i) := by
  have hi := (on_three h s (prev i)).2.2
  rw [next_prev] at hi
  exact hi

theorem side_flux (h : OpenPrism P) (v : Vec3) (p q : ℝ) (i : Fin n) :
    measured v p q (P.normal (side i)) (P.level (side i)) (area P (side i))
        (moment P (side i)) = rim P (density v p q) (side i) := by
  let a := vertex P false (prev i)
  let b := vertex P false i
  let c := vertex P true i
  let d := vertex P true (prev i)
  let N := P.normal (side i)
  let H := P.level (side i)
  change measured v p q N H (volEdge N (c-a) (d-b)) (triMom N a b c + triMom N a c d) = _
  rw [side_area,measure_add, triangle v p q N H a b c (h.unit _) (lateral_on h false i)
    (on_three h false i).2.1 (on_three h true i).2.1,
    triangle v p q N H a c d (h.unit _) (lateral_on h false i) (on_three h true i).2.1
      (lateral_on h true i)]
  exact side_sum P _ (reverse_density v p q) i

theorem total (h : OpenPrism P) (ht : Tangent P) (v : Vec3) (p q : ℝ) :
    ∑ j, measured v p q (P.normal j) (P.level j) (area P j) (moment P j) = 0 := by
  let r : Fin n := ⟨0,by have := h.hn; omega⟩
  rw [← cancel P (density v p q) (reverse_density v p q) r]
  apply sum_congr rfl
  intro j _
  cases j with
  | inl s => exact cap_flux h ht v p q s
  | inr i => exact side_flux h v p q i

theorem minkowski (h : OpenPrism P) (ht : Tangent P) (v : Vec3) :
    ∑ j, area P j * dot3 v (P.normal j) = 0 := by
  simpa only [measured,mul_zero,zero_mul,add_zero,one_mul,sub_zero] using total h ht v 1 0

theorem second (h : OpenPrism P) (ht : Tangent P) (hc : Centered P) (v : Vec3) :
    ∑ j, area P j * dot3 v (P.normal j) ^ 2 = volume P * dot3 v v := by
  have he (j : Face n) : measured v 0 1 (P.normal j) (P.level j) (area P j) (moment P j) =
      3 * (area P j * dot3 v (P.normal j)^2) - (P.level j * area P j) * dot3 v v := by
    rw [measured,hc,dot_scale]
    ring
  have ht' := total h ht v 0 1
  simp only [he,sum_sub_distrib,← mul_sum,← sum_mul] at ht'
  unfold volume
  linarith only [ht']

theorem surface_sum (ht : Tangent P) :
    area P (cap true) + area P (cap false) + ∑ i, area P (side i) = 3 * volume P := by
  rw [← sum_faces (area P),volume]
  simp only [show ∀ j, P.level j = 1 from ht,one_mul]
  ring

end
end SteinitzPrism.Mesh.Flux
