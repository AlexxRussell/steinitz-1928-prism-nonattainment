module

public import PrismProofs.SteinitzPrism.BoxLower

@[expose] public section

namespace SteinitzPrism
noncomputable section
open Packing

theorem boxes_are_sufficient {m n : ℤ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : AllPassed (Fr.rat m a) (Fr.rat n b)) :
    SharpLocal ((m:ℝ)/a) ((n:ℝ)/b) := by
  intro f hf hB
  exact hf.local_result (Box.positive (hf.box_domain hB) ha hb h)

end
end SteinitzPrism
