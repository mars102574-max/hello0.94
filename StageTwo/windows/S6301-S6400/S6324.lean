import Direct300.Schedule

namespace Direct300.S6324

def slice : Slice := ⟨22050445585, 22053774298, 73623510375, 73635154327, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208045 := by decide +kernel

def plan : Schedule 22050445585 22053774298 73623510375 73635154327 :=
  .leaf slice bounds.1

end Direct300.S6324
