module

public import PrismProofs.SteinitzPrism.PackFive
public import PrismProofs.SteinitzPrism.PackUnique

@[expose] public section

namespace SteinitzPrism.Packing
noncomputable section

def Five.atPoint (u : Five ℝ) (s l : ℝ) : ℝ :=
  u.c + u.b*s + u.a*s^2 + u.l*l^2 - u.f*l/Real.sqrt 3

def cellsReal (v : Cells) : Five ℝ :=
  ⟨v.c,(v.b:ℝ)-limit,v.a,v.l,v.f⟩

def Strong (q : Bool) (v : Five ℝ) : Prop :=
  ∀ s l, 0 ≤ v.atPoint s l ∧ (q = true → 0 < v.atPoint s l)

theorem cone (v : Five ℝ) (ha : 0 < v.a) (hl : 0 < v.l)
    (h : 3*v.b*v.b*v.l+v.f*v.f*v.a < 12*v.c*v.a*v.l) (s l : ℝ) :
    0 < v.atPoint s l := by
  let z := l/Real.sqrt 3
  have hh : l^2 = 3*z^2 := by
    unfold z
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have he : 12*v.a*v.l*v.atPoint s l =
      (12*v.c*v.a*v.l - (3*v.b*v.b*v.l+v.f*v.f*v.a)) +
      3*v.l*(2*v.a*s+v.b)^2 + v.a*(6*v.l*z-v.f)^2 := by
    unfold Five.atPoint
    rw [mul_div_assoc,hh]
    change 12*v.a*v.l*(v.c+v.b*s+v.a*s^2+v.l*(3*z^2)-v.f*z) = _
    ring
  apply pos_of_mul_pos_right _ (show 0 ≤ 12*v.a*v.l by positivity)
  rw [he]
  have := sub_pos.mpr h
  positivity

theorem Cells.delta_abs (v : Cells) : (v.delta:ℤ) = |(v.b:ℤ)-limit| := by
  unfold delta
  rw [abs_eq_max_neg]
  omega

theorem Cells.strong {v : Cells} {q : Bool} (h : Layout.leaf.test q v = true) :
    Strong q (cellsReal v) := by
  simp [Layout.test,Cells.good,Cells.empty] at h
  intro s l
  rcases h with ⟨⟨⟨_,ha⟩,hl⟩,hg⟩ | ⟨hq,⟨⟨⟨⟨hc,hb⟩,ha⟩,hl⟩,hf⟩⟩
  · have hb : (v.delta:ℝ) * v.delta = ((v.b:ℝ)-limit)*((v.b:ℝ)-limit) := by
      have hh : (v.delta:ℤ) * v.delta = ((v.b:ℤ)-limit)*((v.b:ℤ)-limit) := by
        rw [v.delta_abs,← sq, sq_abs, sq]
      exact_mod_cast hh
    have hg' : 3*(v.delta:ℝ)*v.delta*v.l+(v.f:ℝ)*v.f*v.a < 12*(v.c:ℝ)*v.a*v.l :=
      by exact_mod_cast hg
    have hh : 0 < (cellsReal v).atPoint s l := by
      apply cone
      · simp [cellsReal,ha]
      · simp [cellsReal,hl]
      · simp only [cellsReal]
        rw [mul_assoc (3:ℝ),← hb,← mul_assoc]
        exact hg'
    exact ⟨hh.le,fun _ => hh⟩
  · simp [hq,Five.atPoint,cellsReal,hc,hb,ha,hl,hf]

end
end SteinitzPrism.Packing
