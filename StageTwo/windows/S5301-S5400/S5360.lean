import Direct300.Schedule

namespace Direct300.S5360

def slice : Slice := ⟨18830295442, 18833648235, 62398743148, 62410387100, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209550 := by decide +kernel

def plan : Schedule 18830295442 18833648235 62398743148 62410387100 :=
  .leaf slice bounds.1

end Direct300.S5360
