module

public import PrismProofs.SteinitzPrism.BoxTables

@[expose] public section

namespace SteinitzPrism.Packing

theorem panel1_pass6 : check6 panel1 = true :=
  check6_of_scan (by decide +kernel)

end SteinitzPrism.Packing
