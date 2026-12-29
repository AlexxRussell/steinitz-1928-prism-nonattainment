module

public import PrismProofs.SteinitzPrism.LimitHull

@[expose] public section

namespace SteinitzPrism.Mesh.Closure
noncomputable section
open SphereProof
variable {n : ℕ} {P : Planes n} {d : Trace n}

theorem only_tight (h : OpenPrism P) (s : Bool) (i : Fin n) (j : Face n)
    (he : dot3 (P.normal j) (vertex P s i) = P.level j) : incident s i j := by
  by_contra hn
  exact (h.strict s i j hn).ne he

theorem corners_distinct (h : OpenPrism P) : Function.Injective (corner (data P)) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ he
  change vertex P s i = vertex P t j at he
  have ha := (Basic.on_three h s i).1
  have hb := (Basic.on_three h s i).2.1
  rw [he] at ha hb
  have hs := only_tight h t j _ ha
  simp only [incident,cap,side,Sum.inl.injEq,reduceCtorEq,or_false] at hs
  subst t
  have hi := only_tight h s j _ hb
  simp only [incident,cap,side,Sum.inr.injEq,reduceCtorEq,false_or] at hi
  rcases hi with rfl|hij
  · rfl
  subst i
  exact ((Basic.forward h s j).ne (by rw [he,(Basic.on_three h s j).2.1])).elim

theorem corner_correspondence (w : Weak d) (h : OpenPrism P) (hb : body P = hull d) :
    ∃ a : Bool × Fin n → Bool × Fin n, Function.Bijective a ∧
      ∀ k, corner d (a k) = corner (data P) k := by
  have eq (k : Bool × Fin n) : ∃ i, corner d i = corner (data P) k := by
    have hk : corner (data P) k ∈ hull d := by rw [← hb]; exact vertex_inside h _ _
    obtain ⟨i,hi⟩ := support_in_hull w hk (exposure (data P) k.1 k.2)
    have hx : corner d i ∈ body P := by rw [hb]; exact corner_mem _ _
    exact ⟨i,((weak_of_open h).exposed (regular_of_open h) k.1 k.2 _ hx hi).symm⟩
  choose a ha using eq
  refine ⟨a,Finite.injective_iff_bijective.mp ?_,ha⟩
  intro k l he
  apply corners_distinct h
  rw [← ha,← ha,he]

theorem regular_triple (h : OpenPrism P) {s : Bool} {i : Fin n} {a b c : Face n}
    (ha : incident s i a) (hb : incident s i b) (hc : incident s i c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    det3 (P.normal a) (P.normal b) (P.normal c) ≠ 0 := by
  have h1 := Basic.independent h s i
  have h2 := (d_rot _ _ _).symm.trans_ne h1
  have h3 := (d_rot _ _ _).symm.trans_ne h2
  have r1 := (d_swap _ _ _).trans_ne (neg_ne_zero.mpr h1)
  have r2 := (d_swap _ _ _).trans_ne (neg_ne_zero.mpr h2)
  have r3 := (d_swap _ _ _).trans_ne (neg_ne_zero.mpr h3)
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl
  all_goals first | exact (hab rfl).elim | exact (hac rfl).elim | exact (hbc rfl).elim | assumption

end
end SteinitzPrism.Mesh.Closure
