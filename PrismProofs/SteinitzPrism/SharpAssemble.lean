module

public import PrismProofs.SteinitzPrism.MeshConclusion
public import PrismProofs.SteinitzPrism.SharpGlobal

@[expose] public section

namespace SteinitzPrism.Mesh
noncomputable section

theorem reduction_by_boxes (s : SharpLocal (20059/10000) 1) (t : SharpLocal (7/3) (19/20))
    {n : ℕ} (hn : 6 ≤ n) (P : Planes n) (hp : OpenPrism P) :
    ∃ Q : Planes n, OpenPrism Q ∧ quotient Q < quotient P :=
  improvement_of_no_minimum P hp (reduce_to_volumes (sharp_six s) (sharp_seven t) hn P)

end
end SteinitzPrism.Mesh
