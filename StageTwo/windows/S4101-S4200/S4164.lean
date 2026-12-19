import Direct300.Schedule

namespace Direct300.S4164

def slice : Slice := ⟨14798914992, 14802305518, 48472360236, 48484005243, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211908 := by decide +kernel

def plan : Schedule 14798914992 14802305518 48472360236 48484005243 :=
  .leaf slice bounds.1

end Direct300.S4164
