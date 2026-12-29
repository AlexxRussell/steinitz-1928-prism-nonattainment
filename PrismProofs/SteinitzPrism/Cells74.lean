module

public import PrismProofs.SteinitzPrism.BoxTables

@[expose] public section

namespace SteinitzPrism.Packing

theorem panel4_pass7 : check7 panel4 = true := by decide +kernel

end SteinitzPrism.Packing
