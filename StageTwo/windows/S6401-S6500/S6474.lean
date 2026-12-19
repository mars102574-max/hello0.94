import Direct300.Schedule

namespace Direct300.S6474

def slice : Slice := ⟨22549499112, 22552824439, 75370102786, 75381746737, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207833 := by decide +kernel

def plan : Schedule 22549499112 22552824439 75370102786 75381746737 :=
  .leaf slice bounds.1

end Direct300.S6474
