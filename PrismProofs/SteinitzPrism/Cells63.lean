module

public import PrismProofs.SteinitzPrism.BoxTables

@[expose] public section

namespace SteinitzPrism.Packing

theorem panel3_pass6 : check6 panel3 = true := by decide +kernel

end SteinitzPrism.Packing
