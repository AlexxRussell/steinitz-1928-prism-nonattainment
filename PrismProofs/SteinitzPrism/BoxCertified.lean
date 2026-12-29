module

public import PrismProofs.SteinitzPrism.BoxCover

@[expose] public section

namespace SteinitzPrism.Packing
noncomputable section

theorem unit_coord {z : ℝ} (h : 0 ≤ z) : 0 ≤ z/(1+z) ∧ z/(1+z) ≤ 1 :=
  ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 1+z)).mpr (by linarith)⟩

theorem Pt.toUnit {t : Pt} (h : t.Nonneg) :
    ∃ d : Box (Lifted t), d.map Lifted.code = units ∧ (d.map Lifted.val).Unit := by
  obtain ⟨hp,hy,hx,hb⟩ := h
  have aux (k : Dim) (v : ℝ) (hv : 0 ≤ v) (he : k.ev t = v) (hd : k.ev t.shift = 1+v) :
      Valid t (v/(1+v)) (Fr.unit k) := by
    simpa [Fr.unit] using Valid.axis k v hv he hd 0 1 (by decide : 0 < (1:ℕ))
  have p := aux ep t.p hp (by simp [Dim.ev,ep]) (by simp [Dim.ev,ep,shift])
  have y := aux ey t.y hy (by simp [Dim.ev,ey]) (by simp [Dim.ev,ey,shift])
  have x := aux ex t.x hx (by simp [Dim.ev,ex]) (by simp [Dim.ev,ex,shift])
  have b := aux eb t.b hb (by simp [Dim.ev,eb]) (by simp [Dim.ev,eb,shift])
  exact ⟨⟨⟨_,_,p⟩,⟨_,_,y⟩,⟨_,_,x⟩,⟨_,_,b⟩⟩,rfl,
    unit_coord hp,unit_coord hy,unit_coord hx,unit_coord hb⟩

def Box.Positive (w : Box ℝ) (L r : ℝ) :=
  ∃ c : Control ℝ, c.Good ∧ ∀ s l : ℝ, 0 < (w.result L r c).atPoint s l

theorem Panel.certified {w : Box ℝ} {u : Panel} (h : u.Contains w) (ho : u.ok = true)
    {m n : ℤ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : u.test (Fr.rat m a) (Fr.rat n b) = true) :
    w.Positive ((m:ℝ)/a) ((n:ℝ)/b) := by
  obtain ⟨t,ht,v,rfl,hv⟩ := Panel.preimage h
  obtain ⟨d,hd,hf⟩ := Pt.toUnit ht
  exact ⟨_,Panel.good ho hf,Panel.sound ht v d hv hd
    ⟨_,_,Valid.rat t m ha⟩ ⟨_,_,Valid.rat t n hb⟩ hc⟩

def AllPassed (L r : Fr) : Prop :=
  panel0.test L r = true ∧ panel1.test L r = true ∧ panel2.test L r = true ∧
  panel3.test L r = true ∧ panel4.test L r = true

theorem Box.positive {w : Box ℝ} (h : w.Domain)
    {m n : ℤ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : AllPassed (Fr.rat m a) (Fr.rat n b)) :
    w.Positive ((m:ℝ)/a) ((n:ℝ)/b) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hc
  rcases Box.cover h with H|H|H|H|H
  · exact Panel.certified H panel0_ok ha hb h0
  · exact Panel.certified H panel1_ok ha hb h1
  · exact Panel.certified H panel2_ok ha hb h2
  · exact Panel.certified H panel3_ok ha hb h3
  · exact Panel.certified H panel4_ok ha hb h4

end
end SteinitzPrism.Packing
