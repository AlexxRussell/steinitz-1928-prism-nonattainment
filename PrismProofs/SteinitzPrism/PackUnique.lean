module

public import PrismProofs.SteinitzPrism.PackTerms

@[expose] public section

namespace SteinitzPrism.Packing.Rep
noncomputable section
variable {t : Pt} {x y : ℝ} {u v : Code}

theorem scale (n : ℤ) (h : Rep t x u) : Rep t ((n:ℝ)*x) (u.scale n) := by
  simpa [Code.mono,origin,Dim.key,Dim.ev,Code.mul,Code.scale,Dim.plus] using
    (mono t origin n).mul h

theorem vanish (h : Rep t x u) (hfit : u.dim.fits = true)
    (hsmall : u.mass < radix) (hz : u.num = 0) : x = 0 := by
  obtain ⟨L,hL,hn,hm,hr⟩ := h
  rw [← hr]
  have h1 := balanced L (radix:ℤ) u.dim.key Term.z (fun a => a.k.key)
    (fun j => (Dim.decode j).ev t) (fun i hi => Dim.key_le (hL i hi))
    (hm.trans_lt (by exact_mod_cast hsmall)) (hn.trans hz)
  convert h1 using 1
  unfold valR
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [Dim.decode_key (hL a ha) hfit]
  rfl

theorem unique (h : Rep t x u) (g : Rep t y v) (e : u.same v = true) : x = y := by
  simp [Code.same,Dim.fits] at e
  have hg := h.add (g.scale (-1))
  have h0 : x + ((-1:ℤ):ℝ)*y = 0 := by
    apply hg.vanish
    · simp [Code.add,Code.scale,Dim.join,Dim.fits]
      omega
    · simp [Code.add,Code.scale]
      omega
    · simp [Code.add,Code.scale]
      omega
  norm_num at h0
  linarith

end
end SteinitzPrism.Packing.Rep
