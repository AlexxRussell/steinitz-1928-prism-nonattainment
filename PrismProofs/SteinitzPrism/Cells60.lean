module

public import PrismProofs.SteinitzPrism.BoxTables

@[expose] public section

namespace SteinitzPrism.Packing

theorem panel0_pass6 : check6 panel0 = true :=
  check6_of_scan (by decide +kernel)

end SteinitzPrism.Packing
