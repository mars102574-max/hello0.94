import Direct300.Schedule

namespace Direct300.S6330

def slice : Slice := ⟨22070417516, 22073746091, 73693374072, 73705018020, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208036 := by decide +kernel

def plan : Schedule 22070417516 22073746091 73693374072 73705018020 :=
  .leaf slice bounds.1

end Direct300.S6330
