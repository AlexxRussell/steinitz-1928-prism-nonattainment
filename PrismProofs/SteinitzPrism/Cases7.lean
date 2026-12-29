module

public import PrismProofs.SteinitzPrism.BoxLocal
public import PrismProofs.SteinitzPrism.Cells70
public import PrismProofs.SteinitzPrism.Cells71
public import PrismProofs.SteinitzPrism.Cells72
public import PrismProofs.SteinitzPrism.Cells73
public import PrismProofs.SteinitzPrism.Cells74

@[expose] public section

namespace SteinitzPrism
noncomputable section
open Packing

theorem local_box_7 : SharpLocal (7/3) (19/20) := by
  have h : AllPassed (Fr.rat 7 3) (Fr.rat 19 20) :=
    ⟨panel0_pass7,panel1_pass7,panel2_pass7,panel3_pass7,panel4_pass7⟩
  simpa using boxes_are_sufficient (by decide) (by decide) h

end
end SteinitzPrism
