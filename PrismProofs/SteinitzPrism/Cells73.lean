module

public import PrismProofs.SteinitzPrism.BoxTables

@[expose] public section

namespace SteinitzPrism.Packing

theorem panel3_pass7 : check7 panel3 = true := by decide +kernel

end SteinitzPrism.Packing
