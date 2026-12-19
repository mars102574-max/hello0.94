import Direct300.Schedule

namespace Direct300.S4330

def slice : Slice := ⟨15361256409, 15364641086, 50405431801, 50417076809, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211543 := by decide +kernel

def plan : Schedule 15361256409 15364641086 50405431801 50417076809 :=
  .leaf slice bounds.1

end Direct300.S4330
