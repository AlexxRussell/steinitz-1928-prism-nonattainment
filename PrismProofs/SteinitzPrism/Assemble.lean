module

public import PrismProofs.SteinitzPrism.MeshData
public import PrismProofs.SteinitzPrism.StationaryBound

@[expose] public section

/-! The exact interface between the finite polygon formulation, stationarity,
the two volume comparisons and the local algebraic estimates. -/
namespace SteinitzPrism.Mesh
open Finset
noncomputable section

theorem tangent_quotient {n : ℕ} {P : Planes n} (ht : Tangent P)
    (hp : 0 < volume P) : quotient P = 27 * volume P := by
  have hv : surface P = 3 * volume P := by
    unfold surface volume
    simp only [show ∀ j, P.level j = 1 from ht, one_mul]
    ring
  unfold quotient
  rw [hv]
  field_simp [hp.ne']
  ring

theorem exclude_minimum {n : ℕ} (hn : 6 ≤ n)
    (insphere : ∀ P : Planes n, Minimum P → ∃ Q : Planes n, Minimum Q ∧ Tangent Q)
    (frame : ∀ P : Planes n, Minimum P → Tangent P →
      ∃ Q : Planes n, Minimum Q ∧ Tangent Q ∧ Framed Q)
    (variation_test : ∀ P : Planes n, Minimum P → Tangent P → Centered P ∧ Stable P)
    (data : ∀ P : Planes n, OpenPrism P → Tangent P → Centered P → Framed P → Stable P →
      ∃ Q : StationaryUnitPrism n, Q.V = volume P)
    (six : ∃ Q : Planes 6, OpenPrism Q ∧ quotient Q ≤ 27 * q20Volume)
    (seven : ∀ m : ℕ, 7 ≤ m → ∃ Q : Planes m, OpenPrism Q ∧ quotient Q ≤ 27 * (4 * Real.sqrt 3))
    (f6 : SixLocal) (f7 : SevenLocal) (P : Planes n) : ¬ Minimum P := by
  intro hP
  obtain ⟨U,hU,tU⟩ := insphere P hP
  obtain ⟨W,hW,tW,bW⟩ := frame U hU tU
  obtain ⟨cW,sW⟩ := variation_test W hW tW
  obtain ⟨Q,hQ⟩ := data W hW.1 tW cW bW sW
  have hq := tangent_quotient tW (show 0 < volume W from hQ ▸ Q.hVpos)
  rw [← hQ] at hq
  rcases hn.eq_or_lt with he|hg
  · subst n
    obtain ⟨M,hm,hb⟩ := six
    have hmin := hW.2 M hm
    linarith only [hq, hmin, hb, stationary_six f6 Q]
  · obtain ⟨M,hm,hb⟩ := seven n hg
    have hmin := hW.2 M hm
    linarith only [hq, hmin, hb, stationary_seven f7 hg Q]

theorem improvement_of_no_minimum {n : ℕ} (P : Planes n) (h : OpenPrism P)
    (hne : ¬ Minimum P) : ∃ Q : Planes n, OpenPrism Q ∧ quotient Q < quotient P := by
  by_contra! hh
  exact hne ⟨h, hh⟩

end
end SteinitzPrism.Mesh
