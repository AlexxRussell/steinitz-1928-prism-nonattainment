module

public import PrismProofs.SteinitzPrism.PackSound
public import PrismProofs.SteinitzPrism.BoxGrid

@[expose] public section

namespace SteinitzPrism.Packing
noncomputable section

instance : Scalars ℝ := ⟨fun z d _ => (z:ℝ)/(d:ℝ)⟩
theorem frac_real (z : ℤ) (d : ℕ) [NeZero d] : (frac z d : ℝ) = (z:ℝ)/(d:ℝ) := rfl
theorem whole_real (z : ℤ) : (whole z : ℝ) = (z:ℝ) := by
  simp [whole,frac_real]

structure Lifted (t : Pt) where
  val : ℝ
  code : Fr
  valid : Valid t val code

def Control.map {α β : Type} (f : α → β) (c : Control α) : Control β :=
  ⟨f c.mu, f c.aa, f c.cc, f c.bb, f c.nu, f c.eta, f c.eta2⟩
def Box.map {α β : Type} (f : α → β) (w : Box α) : Box β :=
  ⟨f w.p, f w.y, f w.x, f w.B⟩

variable {t : Pt}

instance : Scalars (Lifted t) :=
  ⟨fun z d _ => ⟨(z:ℝ)/(d:ℝ),Fr.rat z d,Valid.rat t z (NeZero.pos d)⟩⟩
instance : Add (Lifted t) :=
  ⟨fun a b => ⟨a.val+b.val,a.code+b.code,a.valid.add b.valid⟩⟩
instance : Sub (Lifted t) :=
  ⟨fun a b => ⟨a.val-b.val,a.code-b.code,a.valid.sub b.valid⟩⟩
instance : Neg (Lifted t) := ⟨fun a => ⟨-a.val,-a.code,a.valid.neg⟩⟩
instance : Mul (Lifted t) :=
  ⟨fun a b => ⟨a.val*b.val,a.code*b.code,a.valid.mul b.valid⟩⟩

theorem Box.agrees (w : Box (Lifted t)) (L r : Lifted t) (c : Control (Lifted t)) :
    Agrees t ((w.map Lifted.val).result L.val r.val (c.map Lifted.val))
      ((w.map Lifted.code).result L.code r.code (c.map Lifted.code)) :=
  let u := w.result L r c
  ⟨u.c.valid,u.b.valid,u.a.valid,u.l.valid,u.f.valid⟩

theorem Arc.val (u : Arc) (w : Box (Lifted t)) :
    (u.atBox w).map Lifted.val = u.atBox (w.map Lifted.val) := by cases u <;> rfl
theorem Arc.code (u : Arc) (w : Box (Lifted t)) :
    (u.atBox w).map Lifted.code = u.atBox (w.map Lifted.code) := by cases u <;> rfl

theorem Panel.val (u : Panel) (w : Box (Lifted t)) :
    (u.atBox w).map Lifted.val = u.atBox (w.map Lifted.val) := by
  unfold Panel.atBox
  rw [← Arc.val, ← Arc.val]
  rfl

theorem Panel.code (u : Panel) (w : Box (Lifted t)) :
    (u.atBox w).map Lifted.code = u.atBox (w.map Lifted.code) := by
  unfold Panel.atBox
  rw [← Arc.code, ← Arc.code]
  rfl

theorem Panel.sound {u : Panel} (ht : t.Nonneg)
    (w d : Box (Lifted t)) (hw : w.map Lifted.code = u.input) (hd : d.map Lifted.code = units)
    (L r : Lifted t) (h : u.test L.code r.code = true) (s l : ℝ) :
    0 < ((w.map Lifted.val).result L.val r.val (u.atBox (d.map Lifted.val))).atPoint s l := by
  have he := w.agrees L r (u.atBox d)
  rw [Panel.val,Panel.code,hw,hd] at he
  exact verifyRows_sound ht he h s l

end
end SteinitzPrism.Packing
