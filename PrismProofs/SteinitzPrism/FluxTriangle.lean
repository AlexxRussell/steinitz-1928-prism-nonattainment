module

public import PrismProofs.SteinitzPrism.MeshBoundary

@[expose] public section

/-! The two divergence identities on an oriented triangle follow from the
three-dimensional alternating form. Summing will leave only edge terms. -/
namespace SteinitzPrism.Mesh.Flux
open Basic
noncomputable section

def density (v : Vec3) (p q : ℝ) (x y : Vec3) : ℝ :=
  (p + q * (dot3 v x + dot3 v y)) * volEdge v x y

def measured (v : Vec3) (p q : ℝ) (N : Vec3) (h A : ℝ) (M : Vec3) : ℝ :=
  (p * A + 3 * q * dot3 v M) * dot3 v N - q * h * A * dot3 v v

theorem flip (v a b : Vec3) : volEdge v a b = - volEdge v b a := by
  unfold volEdge det3 dot3 cross3
  ring

theorem reverse_density (v : Vec3) (p q : ℝ) (a b : Vec3) :
    density v p q a b = -density v p q b a := by
  rw [density,density,flip v a b]
  ring

theorem mult_det (N v a b : Vec3) :
    dot3 N N * volEdge v a b =
    dot3 v N * volEdge N a b + dot3 N a * volEdge v N b + dot3 N b * volEdge v a N := by
  unfold volEdge det3 dot3 cross3
  ring

theorem projected (N v a b : Vec3) (hn : dot3 N N = 1)
    (ha : dot3 N a = 0) (hb : dot3 N b = 0) :
    dot3 v N * volEdge N a b = volEdge v a b := by
  have e := mult_det N v a b
  rw [hn,ha,hb] at e
  linarith only [e]

theorem tetra (v a b c : Vec3) :
    dot3 v v * volEdge a b c = dot3 v a * volEdge v b c +
    dot3 v b * volEdge v c a + dot3 v c * volEdge v a b := by
  unfold volEdge det3 dot3 cross3
  ring

theorem triangle (v : Vec3) (p q : ℝ) (N : Vec3) (h : ℝ) (a b c : Vec3)
    (hn : dot3 N N = 1) (ha : dot3 N a = h) (hb : dot3 N b = h) (hc : dot3 N c = h) :
    measured v p q N h (volEdge N (b - a) (c - a)) (triMom N a b c) =
    perimeter (density v p q) a b c := by
  have hu : dot3 N (b-a) = 0 := by rw [dot_sub,ha,hb,sub_self]
  have hw : dot3 N (c-a) = 0 := by rw [dot_sub,ha,hc,sub_self]
  have h1 := projected N v _ _ hn hu hw
  rw [Fan.move_origin v,flip v a c] at h1
  have h2 := projected N a _ _ hn hu hw
  rw [dot_symm a N,ha] at h2
  have he : volEdge a (b-a) (c-a) = volEdge a b c := by
    simp only [volEdge,det3,dot3,cross3,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [he] at h2
  simp only [measured,triMom,dot_scale,dot_add,perimeter,density]
  have h3 : dot3 v v * (h * volEdge N (b-a) (c-a)) =
      dot3 v a * volEdge v b c + dot3 v b * volEdge v c a + dot3 v c * volEdge v a b := by
    rw [h2,tetra]
  linarith only [congrArg (fun t : ℝ => (p + q * (dot3 v a + dot3 v b + dot3 v c)) * t) h1,
    congrArg (fun t : ℝ => q * t) h3]

theorem measure_sum {ι : Type} (v : Vec3) (p q : ℝ) (N : Vec3) (h t : ℝ)
    (I : Finset ι) (A : ι → ℝ) (M : ι → Vec3) :
    measured v p q N h (t * ∑ i ∈ I, A i) (t • ∑ i ∈ I, M i) =
      t * ∑ i ∈ I, measured v p q N h (A i) (M i) := by
  unfold measured
  rw [dot_scale,Cap.dot_sum,Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum]
  ring

theorem measure_add (v : Vec3) (p q : ℝ) (N : Vec3) (h A B : ℝ) (M W : Vec3) :
    measured v p q N h (A+B) (M+W) =
    measured v p q N h A M + measured v p q N h B W := by
  simp only [measured,dot_add]
  ring

end
end SteinitzPrism.Mesh.Flux
