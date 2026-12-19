import Direct300.Schedule

namespace Direct300.S6402

def slice : Slice := ⟨22310016794, 22313343735, 74531738430, 74543382379, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207934 := by decide +kernel

def plan : Schedule 22310016794 22313343735 74531738430 74543382379 :=
  .leaf slice bounds.1

end Direct300.S6402
