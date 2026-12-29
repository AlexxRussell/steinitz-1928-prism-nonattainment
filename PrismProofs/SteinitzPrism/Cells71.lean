module

public import PrismProofs.SteinitzPrism.BoxTables

@[expose] public section

namespace SteinitzPrism.Packing

theorem panel1_pass7 : check7 panel1 = true := by decide +kernel

end SteinitzPrism.Packing
