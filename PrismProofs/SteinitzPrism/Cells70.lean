module

public import PrismProofs.SteinitzPrism.BoxTables

@[expose] public section

namespace SteinitzPrism.Packing

theorem panel0_pass7 : check7 panel0 = true := by decide +kernel

end SteinitzPrism.Packing
