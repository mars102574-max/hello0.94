import Direct300.Schedule

namespace Direct300.S2975

def slice : Slice := ⟨10739002625, 10742444285, 34626444026, 34638089033, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215104 := by decide +kernel

def plan : Schedule 10739002625 10742444285 34626444026 34638089033 :=
  .leaf slice bounds.1

end Direct300.S2975
