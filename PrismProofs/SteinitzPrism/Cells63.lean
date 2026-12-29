module

public import PrismProofs.SteinitzPrism.BoxTables

@[expose] public section

namespace SteinitzPrism.Packing

theorem panel3_pass6 : check6 panel3 = true :=
  check6_of_scan (by decide +kernel)

end SteinitzPrism.Packing
