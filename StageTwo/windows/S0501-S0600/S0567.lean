import Direct300.Schedule

namespace Direct300.S0567

def slice : Slice := ⟨2217549032, 2221262246, 6593437283, 6605069250, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 232076 := by decide +kernel

def plan : Schedule 2217549032 2221262246 6593437283 6605069250 :=
  .leaf slice bounds.1

end Direct300.S0567
