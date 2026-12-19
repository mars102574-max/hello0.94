import Direct300.Schedule

namespace Direct300.S6465

def slice : Slice := ⟨22519570170, 22522895697, 75265307242, 75276951190, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207846 := by decide +kernel

def plan : Schedule 22519570170 22522895697 75265307242 75276951190 :=
  .leaf slice bounds.1

end Direct300.S6465
