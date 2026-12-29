module

public import PrismProofs.SteinitzPrism.LimitCorner
public import PrismProofs.SteinitzPrism.LimitFacet

@[expose] public section

/-! Exclude even an unrelated relabeling of the limit as an open
n-prism. The vertex and facet counts force both correspondences to
be bijections, with all three active normals preserved at each corner. -/
namespace SteinitzPrism.Mesh.Closure
noncomputable section
variable {n : ℕ} {P : Planes n} {d : Trace n}

theorem same_body_regular (w : Weak d) (h : OpenPrism P) (hb : body P = body (planes d))
    (he : body P = hull d) : Regular d ∧ Function.Injective (corner d) := by
  obtain ⟨a,ha,hv⟩ := corner_correspondence w h he
  obtain ⟨b,hb',hf⟩ := presentation h hb w.unit
  have assign {k : Bool × Fin n} {s : Bool} {i : Fin n} (hk : a k = (s,i))
      {f : Face n} (hit : incident s i (b f)) : incident k.1 k.2 f := by
    apply only_tight h
    have h₁ : dot3 ((planes d).normal (b f)) (corner d (a k)) = (planes d).level (b f) := by
      rw [hk]
      exact w.tight s i _ hit
    rw [(hf f).1,(hf f).2,hv] at h₁
    exact h₁
  constructor
  · intro s i
    obtain ⟨k,hk⟩ := ha.2 (s,i)
    obtain ⟨l,hl⟩ := hb'.2 (cap s)
    obtain ⟨m,hm⟩ := hb'.2 (side i)
    obtain ⟨r,hr⟩ := hb'.2 (side (succ i))
    have h1 : incident k.1 k.2 l := assign hk (by rw [hl]; exact Or.inl rfl)
    have h2 : incident k.1 k.2 m := assign hk (by rw [hm]; exact Or.inr (Or.inl rfl))
    have h3 : incident k.1 k.2 r := assign hk (by rw [hr]; exact Or.inr (Or.inr rfl))
    have hlm : l ≠ m := by
      intro eq
      have hh := hl.symm.trans ((congrArg b eq).trans hm)
      cases hh
    have hlr : l ≠ r := by
      intro eq
      have hh := hl.symm.trans ((congrArg b eq).trans hr)
      cases hh
    have hmr : m ≠ r := by
      intro eq
      have hh := hm.symm.trans ((congrArg b eq).trans hr)
      exact Basic.next_ne (le_trans (by decide) h.hn) i (Sum.inr.inj hh.symm)
    change det3 ((planes d).normal (cap s)) ((planes d).normal (side i))
      ((planes d).normal (side (succ i))) ≠ 0
    rw [← hl,← hm,← hr,(hf l).1,(hf m).1,(hf r).1]
    exact regular_triple h h1 h2 h3 hlm hlr hmr
  · intro l m eq
    obtain ⟨i,rfl⟩ := ha.2 l
    obtain ⟨j,rfl⟩ := ha.2 m
    rw [hv,hv] at eq
    exact congrArg a (corners_distinct h eq)

theorem no_presentation (w : Weak d) (hb : body (planes d) = hull d)
    (hd : Degenerates d) : ¬ ∃ P : Planes n, OpenPrism P ∧ body P = hull d := by
  rintro ⟨P,h,hp⟩
  obtain ⟨hr,hi⟩ := same_body_regular w h (hp.trans hb.symm) hp
  rcases hd with ⟨a,b,hab,he⟩|⟨s,i,he⟩
  · exact hab (hi he)
  · exact hr s i he

end
end SteinitzPrism.Mesh.Closure
