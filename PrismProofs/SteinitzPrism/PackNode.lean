module

public import PrismProofs.SteinitzPrism.PackCone

@[expose] public section

namespace SteinitzPrism.Packing
noncomputable section

def Pt.Nonneg (t : Pt) := 0 ≤ t.p ∧ 0 ≤ t.y ∧ 0 ≤ t.x ∧ 0 ≤ t.b

theorem Pt.mono {t : Pt} (h : t.Nonneg) (k : Dim) : 0 ≤ k.ev t := by
  obtain ⟨hp,hy,hx,hb⟩ := h
  unfold Dim.ev
  positivity

def Tagged (t : Pt) (v : Five ℝ) (u : Five Code) : Prop :=
  Rep t v.c u.c ∧ Rep t v.b u.b ∧ Rep t v.a u.a ∧ Rep t v.l u.l ∧ Rep t v.f u.f

def Layout.tag (d : Layout) (z : ℤ) : Code := ⟨z,d.mass,d.dim⟩

theorem initial (t : Pt) (z : ℤ) (h : |z| ≤ (limit:ℤ)) :
    Rep t (z:ℝ) (Layout.leaf.tag z) := by
  refine ⟨[⟨origin,z⟩],?_,?_,?_,?_⟩
  · simp [Layout.tag,Layout.dim,Dim.below]
  · simp [Layout.tag,valZ,Term.num,Dim.key,origin]
  · simpa [valZ,Layout.tag,Layout.mass] using h
  · simp [valR,Term.real,Dim.ev,origin]

theorem Cells.initial {v : Cells} {q : Bool} (t : Pt) (h : Layout.leaf.test q v = true) :
    Tagged t (cellsReal v) (Layout.leaf.codes v) := by
  have hm : v.c ≤ limit ∧ v.delta ≤ limit ∧ v.a ≤ limit ∧ v.l ≤ limit ∧ v.f ≤ limit := by
    simp only [Layout.test,Bool.or_eq_true,Cells.good,Cells.empty,Bool.and_eq_true,
      beq_iff_eq,decide_eq_true_eq] at h
    rcases h with h|⟨_,h⟩
    · obtain ⟨⟨⟨⟨hc,hb⟩,ha⟩,hl⟩,hf⟩ := h.1.1.1
      exact ⟨hc,hb,ha,hl,hf⟩
    · simp only [delta]
      omega
  obtain ⟨hc,hb,ha,hl,hf⟩ := hm
  have aux : ∀ z : ℕ, z ≤ limit → Rep t (z:ℝ) (Layout.leaf.tag z) := by
    intro z hz
    simpa using (SteinitzPrism.Packing.initial t (z:ℤ) (by simp [hz]))
  refine ⟨aux _ hc,?_,aux _ ha,aux _ hl,aux _ hf⟩
  have h1 := SteinitzPrism.Packing.initial t ((v.b:ℤ)-limit) (by rw [← v.delta_abs]; exact_mod_cast hb)
  push_cast at h1
  exact h1

def Five.plusMul (r : ℝ) (v w : Five ℝ) : Five ℝ :=
  ⟨v.c+r*w.c,v.b+r*w.b,v.a+r*w.a,v.l+r*w.l,v.f+r*w.f⟩

theorem Strong.join {q : Bool} {v w : Five ℝ} (hv : Strong q v)
    (hw : Strong false w) {r : ℝ} (hr : 0 ≤ r) : Strong q (Five.plusMul r v w) := by
  intro s l
  rw [show (Five.plusMul r v w).atPoint s l = v.atPoint s l + r*w.atPoint s l by
    simp only [Five.plusMul,Five.atPoint]; ring]
  have ht := mul_nonneg hr (hw s l).1
  exact ⟨add_nonneg (hv s l).1 ht, fun h => add_pos_of_pos_of_nonneg ((hv s l).2 h) ht⟩

theorem Rep.node {t : Pt} {x y : ℝ} {m n z : ℤ} {k : Dim} {a b : Layout}
    (p : Rep t x (a.tag m)) (s : Rep t y (b.tag n))
    (e : m + (radix:ℤ)^k.key * n = z) :
    Rep t (x + k.ev t*y) ((Layout.node k a b).tag z) := by
  have h := p.add ((Rep.mono t k 1).mul s)
  simp only [Int.cast_one,one_mul,Layout.tag,Code.add,Code.mul,Code.mono,
    Int.natAbs_one] at h
  rw [show Int.ofNat (radix^k.key) = (radix:ℤ)^k.key from Nat.cast_pow radix k.key] at h
  rw [e] at h
  exact h

private theorem parts (n v : ℕ) :
    ((n%v:ℕ):ℤ) + (v:ℤ)*((n/v:ℕ):ℤ) = (n:ℤ) := by exact_mod_cast Nat.mod_add_div n v

theorem Tagged.node {t : Pt} {v w : Five ℝ} {k : Dim} {a b : Layout} {x : Cells}
    (h : Tagged t v (a.codes (x.lo (radix^k.key))))
    (g : Tagged t w (b.codes (x.hi (radix^k.key)))) :
    Tagged t (Five.plusMul (k.ev t) v w) ((Layout.node k a b).codes x) := by
  obtain ⟨hc,hb,ha,hl,hf⟩ := h
  obtain ⟨gc,gb,ga,gl,gf⟩ := g
  have aux (n : ℕ) : ((n%radix^k.key:ℕ):ℤ) +
      (radix:ℤ)^k.key*((n/radix^k.key:ℕ):ℤ) = (n:ℤ) := by
    simpa using parts n (radix^k.key)
  refine ⟨Rep.node hc gc (aux x.c), Rep.node hb gb ?_, Rep.node ha ga (aux x.a),
    Rep.node hl gl (aux x.l), Rep.node hf gf (aux x.f)⟩
  simp only [Cells.lo,Cells.hi, Layout.bias,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  linear_combination aux x.b

theorem Layout.sound {d : Layout} {t : Pt} (ht : t.Nonneg) (v : Cells) (q : Bool)
    (h : d.test q v = true) : ∃ w, Tagged t w (d.codes v) ∧ Strong q w := by
  induction d generalizing v q with
  | leaf => exact ⟨_,Cells.initial t h, Cells.strong h⟩
  | node k a b ia ib =>
    simp only [test,Bool.and_eq_true] at h
    obtain ⟨u,hu,pu⟩ := ia _ _ h.1
    obtain ⟨w,hw,pw⟩ := ib _ _ h.2
    exact ⟨_,Tagged.node hu hw,pu.join pw (Pt.mono ht k)⟩

end
end SteinitzPrism.Packing
