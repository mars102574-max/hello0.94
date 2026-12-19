import Direct300.Schedule

namespace Direct300.S0168

def slice : Slice := ⟨697666250, 701616432, 1945965557, 1957614069, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 246887 := by decide +kernel

def plan : Schedule 697666250 701616432 1945965557 1957614069 :=
  .leaf slice bounds.1

end Direct300.S0168
