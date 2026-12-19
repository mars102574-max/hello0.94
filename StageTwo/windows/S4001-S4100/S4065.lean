import Direct300.Schedule

namespace Direct300.S4065

def slice : Slice := ⟨14463073165, 14466467301, 47319504303, 47331149310, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212134 := by decide +kernel

def plan : Schedule 14463073165 14466467301 47319504303 47331149310 :=
  .leaf slice bounds.1

end Direct300.S4065
