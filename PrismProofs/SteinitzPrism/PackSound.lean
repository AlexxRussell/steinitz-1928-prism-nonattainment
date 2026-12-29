module

public import PrismProofs.SteinitzPrism.PackNode
public import PrismProofs.SteinitzPrism.PackRatio

@[expose] public section

namespace SteinitzPrism.Packing
noncomputable section

def Agrees (t : Pt) (v : Five ℝ) (u : Five Fr) : Prop :=
  Valid t v.c u.c ∧ Valid t v.b u.b ∧ Valid t v.a u.a ∧ Valid t v.l u.l ∧ Valid t v.f u.f

theorem Valid.restore {t : Pt} {x : ℝ} {u : Fr} {n : ℕ} (g : Valid t x u)
    (ok : u.allowed n = true) : Rep t (x*(n:ℝ)*full.ev t.shift) (u.atDen n) := by
  have hsub : u.dim.below full := by
    simp only [Fr.allowed,Dim.leB,Bool.and_eq_true,decide_eq_true_eq] at ok
    unfold Dim.below
    tauto
  have hd : u.den ∣ n := Nat.dvd_of_mod_eq_zero (by
    simp only [Fr.allowed,Bool.and_eq_true,beq_iff_eq] at ok
    exact ok.2)
  have h := g.liftTo full (n/u.den) hsub
  rw [Nat.mul_div_cancel' hd] at h
  exact h

theorem verifyRows_sound {t : Pt} {v : Five ℝ} {u : Five Fr} {n : ℕ} (ht : t.Nonneg)
    (hv : Agrees t v u) (hc : verifyRows n u = true) (s l : ℝ) : 0 < v.atPoint s l := by
  let z := u.map (Fr.atDen n)
  let d := unpack z
  change (accept n u && sameFive z (Layout.grid.codes d) && Layout.grid.test true d) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨ok,hs⟩,hcheck⟩ := hc
  obtain ⟨w,hw,hpos⟩ := Layout.sound ht _ _ hcheck
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [sameFive,Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨hn,oc⟩,ob⟩,oa⟩,ol⟩,oF⟩ := ok
  obtain ⟨⟨⟨⟨sc,sb⟩,sa⟩,sl⟩,sf⟩ := hs
  obtain ⟨vc,vb,va,vl,vf⟩ := hv
  obtain ⟨wc,wb,wa,wl,wf⟩ := hw
  have he : w.atPoint s l = v.atPoint s l * ((n:ℝ)*full.ev t.shift) := by
    unfold Five.atPoint
    rw [← (vc.restore oc).unique wc sc,← (vb.restore ob).unique wb sb,
        ← (va.restore oa).unique wa sa,← (vl.restore ol).unique wl sl,
        ← (vf.restore oF).unique wf sf]
    ring
  have hp := (hpos s l).2 rfl
  rw [he] at hp
  apply pos_of_mul_pos_left hp
  obtain ⟨h1,h2,h3,h4⟩ := ht
  unfold Dim.ev Pt.shift
  positivity

end
end SteinitzPrism.Packing
