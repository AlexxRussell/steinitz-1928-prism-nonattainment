module

public import PrismProofs.SteinitzPrism.BoxTables

@[expose] public section

namespace SteinitzPrism.Packing

theorem panel4_pass6 : check6 panel4 = true := by decide +kernel

end SteinitzPrism.Packing
