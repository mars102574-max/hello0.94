import Direct300.Schedule

namespace Direct300.S6090

def slice : Slice := ⟨21270889746, 21274223918, 70898826214, 70910470163, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208386 := by decide +kernel

def plan : Schedule 21270889746 21274223918 70898826214 70910470163 :=
  .leaf slice bounds.1

end Direct300.S6090
