module

public import PrismProofs.SteinitzPrism.BoxTables

@[expose] public section

namespace SteinitzPrism.Packing

theorem panel2_pass6 : check6 panel2 = true :=
  check6_of_scan (by decide +kernel)

end SteinitzPrism.Packing
