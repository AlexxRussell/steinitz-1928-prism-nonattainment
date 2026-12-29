module

public import PrismProofs.SteinitzPrism.BoxControl
public import PrismProofs.SteinitzPrism.BoxTables

@[expose] public section

namespace SteinitzPrism.Packing
noncomputable section

def Panel.Contains (u : Panel) (w : Box ℝ) :=
  0 ≤ w.p ∧ w.p < 1 ∧ (u.yl:ℝ)/2 ≤ w.y ∧ w.y < (u.yh:ℝ)/2 ∧
  (u.xl:ℝ)/16 ≤ w.x ∧ w.x < (u.xh:ℝ)/16 ∧ 0 ≤ w.B ∧ w.B < 1/3

def Box.Domain (w : Box ℝ) :=
  0 ≤ w.p ∧ w.p < 1 ∧ 0 ≤ w.y ∧ w.y < 1 ∧
  -11/8 ≤ w.x ∧ w.x < 3/8 ∧ 0 ≤ w.B ∧ w.B < 1/3

theorem Box.cover {w : Box ℝ} (h : w.Domain) : panel0.Contains w ∨ panel1.Contains w ∨
    panel2.Contains w ∨ panel3.Contains w ∨ panel4.Contains w := by
  obtain ⟨hp,ht,hy,hy1,hx,hx1,hb,hb1⟩ := h
  rcases lt_or_ge w.x (-5/8) with h0|h0
  · left
    norm_num [Panel.Contains,panel0] ; exact ⟨hp,ht,hy,hy1,by linarith,by linarith,hb,hb1⟩
  right
  rcases lt_or_ge w.x 0 with h1|h1
  · rcases lt_or_ge w.y (1/2) with h2|h2
    · left
      norm_num [Panel.Contains,panel1] ; exact ⟨hp,ht,hy,h2,by linarith,h1,hb,hb1⟩
    · right; left
      norm_num [Panel.Contains,panel2] ; exact ⟨hp,ht,h2,hy1,by linarith,h1,hb,hb1⟩
  right; right
  rcases lt_or_ge w.x (3/16) with h2|h2
  · left
    norm_num [Panel.Contains,panel3] ; exact ⟨hp,ht,hy,hy1,h1,h2,hb,hb1⟩
  · right
    norm_num [Panel.Contains,panel4] ; exact ⟨hp,ht,hy,hy1,h2,by linarith,hb,hb1⟩

theorem axis_preimage (a b : ℤ) (d : ℕ) (hd : 0 < d) (x : ℝ)
    (hl : (a:ℝ)/d ≤ x) (hh : x < (b:ℝ)/d) :
    ∃ u : ℝ, 0 ≤ u ∧ x = ((a:ℝ)+b*u)/((d:ℝ)*(1+u)) := by
  have h0 : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ h0] at hl
  rw [lt_div_iff₀ h0] at hh
  let u := (x*d-a)/(b-x*d)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh.le)
  refine ⟨u,hu,?_⟩
  rw [eq_div_iff (by positivity : (d:ℝ)*(1+u) ≠ 0)]
  have he : u*(b-x*d) = x*d-a := div_mul_cancel₀ _ (sub_pos.mpr hh).ne'
  linarith only [he]

theorem Panel.preimage {w : Box ℝ} {u : Panel} (h : u.Contains w) :
    ∃ t : Pt, t.Nonneg ∧ ∃ v : Box (Lifted t), v.map Lifted.val = w ∧
      v.map Lifted.code = u.input := by
  obtain ⟨hp,hp1,hy,hy1,hx,hx1,hB,hB1⟩ := h
  obtain ⟨p,hp',ep'⟩ := axis_preimage 0 1 1 (by decide) w.p (by simpa using hp) (by simpa using hp1)
  obtain ⟨y,hy',ey'⟩ := axis_preimage u.yl u.yh 2 (by decide) w.y (by simpa using hy) (by simpa using hy1)
  obtain ⟨x,hx',ex'⟩ := axis_preimage u.xl u.xh 16 (by decide) w.x (by simpa using hx) (by simpa using hx1)
  obtain ⟨b,hb',eb'⟩ := axis_preimage 0 1 3 (by decide) w.B (by simpa using hB) (by simpa using hB1)
  let t : Pt := ⟨p,y,x,b⟩
  have pv : Valid t w.p u.input.p := by
    rw [ep']
    exact Valid.axis ep p hp' (by simp [Dim.ev,ep,t])
      (by simp [Dim.ev,ep,t,Pt.shift]) 0 1 (by decide : 0 < (1:ℕ))
  have yv : Valid t w.y u.input.y := by
    rw [ey']
    exact Valid.axis ey y hy' (by simp [Dim.ev,ey,t])
      (by simp [Dim.ev,ey,t,Pt.shift]) u.yl u.yh (by decide : 0 < (2:ℕ))
  have xv : Valid t w.x u.input.x := by
    rw [ex']
    exact Valid.axis ex x hx' (by simp [Dim.ev,ex,t])
      (by simp [Dim.ev,ex,t,Pt.shift]) u.xl u.xh (by decide : 0 < (16:ℕ))
  have bv : Valid t w.B u.input.B := by
    rw [eb']
    exact Valid.axis eb b hb' (by simp [Dim.ev,eb,t])
      (by simp [Dim.ev,eb,t,Pt.shift]) 0 1 (by decide : 0 < (3:ℕ))
  exact ⟨t,⟨hp',hy',hx',hb'⟩,⟨⟨_,_,pv⟩,⟨_,_,yv⟩,⟨_,_,xv⟩,⟨_,_,bv⟩⟩,rfl,rfl⟩

end
end SteinitzPrism.Packing
