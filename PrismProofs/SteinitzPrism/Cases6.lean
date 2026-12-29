module

public import PrismProofs.SteinitzPrism.BoxLocal
public import PrismProofs.SteinitzPrism.Cells60
public import PrismProofs.SteinitzPrism.Cells61
public import PrismProofs.SteinitzPrism.Cells62
public import PrismProofs.SteinitzPrism.Cells63
public import PrismProofs.SteinitzPrism.Cells64

@[expose] public section

namespace SteinitzPrism
noncomputable section
open Packing

theorem local_box_6 : SharpLocal (20059/10000) 1 := by
  have h : AllPassed (Fr.rat 20059 10000) (Fr.rat 1 1) :=
    ⟨panel0_pass6,panel1_pass6,panel2_pass6,panel3_pass6,panel4_pass6⟩
  simpa using boxes_are_sufficient (by decide) (by decide) h

end
end SteinitzPrism
