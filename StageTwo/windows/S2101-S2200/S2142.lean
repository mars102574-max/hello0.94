import Direct300.Schedule

namespace Direct300.S2142

def slice : Slice := ⟨7851923693, 7855416792, 24926151170, 24937796178, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218319 := by decide +kernel

def plan : Schedule 7851923693 7855416792 24926151170 24937796178 :=
  .leaf slice bounds.1

end Direct300.S2142
