module

public import PrismProofs.SteinitzPrism.LimitFlat

@[expose] public section

namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Finset SphereProof
variable {n : ℕ} {P : Planes n}

def rimPoints (u : Bool → Fin n → Vec3) (j : Face n) (i : Fin (deg j)) :=
  u (loc j i).1 (loc j i).2

def start {n : ℕ} (hn : 3 ≤ n) (j : Face n) : Fin (deg j) :=
  ⟨0,by cases j <;> simp [deg]; omega⟩

def signedContent {n : ℕ} (hn : 3 ≤ n) (u : Bool → Fin n → Vec3) (z : Vec3) :=
  ∑ j : Face n, ∑ i : Fin (deg j),
    det3 (rimPoints u j (start hn j) - z) (rimPoints u j i - z)
      (rimPoints u j (walk j i) - z)

theorem cone_det (N a b c z : Vec3) (t : ℝ) (hu : dot3 N N = 1)
    (ha : dot3 N a = t) (hb : dot3 N b = t) (hc : dot3 N c = t) :
    det3 (a-z) (b-z) (c-z) = (t-dot3 N z)*det3 N (b-a) (c-b) := by
  have he : det3 (a-z) (b-z) (c-z) = det3 (a-z) (b-a) (c-b) := by
    simp [det3,dot3,cross3]
    ring
  rw [he,← normal_det N _ _ _ hu (by rw [dot_sub,hc,hb,sub_self]),dot_sub,dot_sub,ha,hb]
  ring

theorem pyramid (h : OpenPrism P) (j : Face n) (z : Vec3) :
    (∑ i : Fin (deg j),
      det3 (rimPoints (vertex P) j (start h.hn j)-z) (rimPoints (vertex P) j i-z)
        (rimPoints (vertex P) j (walk j i)-z)) =
    (P.level j-dot3 (P.normal j) z)*(2*area P j) := by
  rw [← fan_sum P j (point P j (start h.hn j)),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  exact cone_det (P.normal j) (point P j (start h.hn j)) (point P j i)
    (point P j (walk j i)) z (P.level j) (h.unit j) (X_face h _ _ _)
    (X_face h _ _ _) (X_face h _ _ _)

theorem content_eq (h : OpenPrism P) (z : Vec3) :
    signedContent h.hn (vertex P) z = 6 * volume P := by
  have h0 := T_shift h z P.level P.level
  change ∑ j : Face n, dot3 (P.normal j) z * B P j P.level P.level = 0 at h0
  simp only [B_area] at h0
  change ∑ j : Face n, dot3 (P.normal j) z*area P j = 0 at h0
  unfold signedContent
  simp_rw [pyramid h]
  have e (j : Face n) : (P.level j-dot3 (P.normal j) z)*(2*area P j) =
      2*(P.level j*area P j)-2*(dot3 (P.normal j) z*area P j) := by ring
  simp only [e,sum_sub_distrib,← mul_sum,h0,volume]
  ring

end
end SteinitzPrism.Mesh.Closure
