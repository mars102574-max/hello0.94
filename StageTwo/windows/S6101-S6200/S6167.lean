import Direct300.Schedule

namespace Direct300.S6167

def slice : Slice := ⟨21527551622, 21530883972, 71795410320, 71807054268, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208272 := by decide +kernel

def plan : Schedule 21527551622 21530883972 71795410320 71807054268 :=
  .leaf slice bounds.1

end Direct300.S6167
