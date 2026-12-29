module

public import PrismProofs.SteinitzPrism.Assemble
public import PrismProofs.SteinitzPrism.Insphere
public import PrismProofs.SteinitzPrism.Frame
public import PrismProofs.SteinitzPrism.VarComplete
public import PrismProofs.SteinitzPrism.FromMesh
public import PrismProofs.SteinitzPrism.RegularCompetitor
public import PrismProofs.SteinitzPrism.SixCompetitor

@[expose] public section

/-! Reduction of strict improvement in the open prism type to two
volume estimates for stationary unit-support meshes. -/
namespace SteinitzPrism.Mesh
noncomputable section

theorem reduce_to_volumes
    (six : ∀ Q : StationaryUnitPrism 6, q20Volume < Q.V)
    (seven : ∀ {m : ℕ}, 7 ≤ m → ∀ Q : StationaryUnitPrism m, 4*Real.sqrt 3 < Q.V)
    {n : ℕ} (hn : 6 ≤ n) (P : Planes n) : ¬ Minimum P := by
  intro hP
  obtain ⟨U,hU,tU⟩ := insphere hn P hP
  obtain ⟨W,hW,tW,bW⟩ := frame U hU tU
  obtain ⟨cW,sW⟩ := Motion.minimum_variation W hW tW
  obtain ⟨Q,hQ⟩ := fromMesh hn W hW.1 tW cW bW sW
  have hq := tangent_quotient tW (show 0 < volume W from hQ ▸ Q.hVpos)
  rw [← hQ] at hq
  rcases hn.eq_or_lt with he|hg
  · subst n
    obtain ⟨M,hm,hb⟩ := six_competitor
    linarith only [hq,hW.2 M hm,hb,six Q]
  · obtain ⟨M,hm,hb⟩ := regular_competitor hg
    linarith only [hq,hW.2 M hm,hb,seven hg Q]

theorem reduction_by_atlas (s : SixLocal) (t : SevenLocal)
    {n : ℕ} (hn : 6 ≤ n) (P : Planes n) (hp : OpenPrism P) :
    ∃ Q : Planes n, OpenPrism Q ∧ quotient Q < quotient P :=
  improvement_of_no_minimum P hp (reduce_to_volumes (stationary_six s) (stationary_seven t) hn P)

end
end SteinitzPrism.Mesh
