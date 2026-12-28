import SteinitzPrism.SharpAssemble
import SteinitzPrism.MeshInfimum
import SteinitzPrism.Cases6
import SteinitzPrism.Cases7

namespace SteinitzPrism.Mesh
noncomputable section

theorem strict_improvement {n : ℕ} (hn : 6 ≤ n) (P : Planes n) (hp : OpenPrism P) :
    ∃ Q : Planes n, OpenPrism Q ∧ quotient Q < quotient P :=
  reduction_by_boxes local_box_6 local_box_7 hn P hp

theorem steinitz_nonattainment {n : ℕ} (hn : 6 ≤ n) (P : Planes n) (hp : OpenPrism P) :
    sInf (values n) < quotient P :=
  infimum_strict (strict_improvement hn) hp

end
end SteinitzPrism.Mesh
