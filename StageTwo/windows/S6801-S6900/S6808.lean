import Direct300.Schedule

namespace Direct300.S6808

def slice : Slice := ⟨23658941246, 23662259330, 79259181888, 79270825840, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207381 := by decide +kernel

def plan : Schedule 23658941246 23662259330 79259181888 79270825840 :=
  .leaf slice bounds.1

end Direct300.S6808
