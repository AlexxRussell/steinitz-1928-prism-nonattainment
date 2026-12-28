import SteinitzPrism.BoxLocal
import SteinitzPrism.Cells70
import SteinitzPrism.Cells71
import SteinitzPrism.Cells72
import SteinitzPrism.Cells73
import SteinitzPrism.Cells74

namespace SteinitzPrism
noncomputable section
open Packing

theorem local_box_7 : SharpLocal (7/3) (19/20) := by
  have h : AllPassed (Fr.rat 7 3) (Fr.rat 19 20) :=
    ⟨panel0_pass7,panel1_pass7,panel2_pass7,panel3_pass7,panel4_pass7⟩
  simpa using boxes_are_sufficient (by decide) (by decide) h

end
end SteinitzPrism
