import Direct300.Schedule

namespace Direct300.S6403

def slice : Slice := ⟨22313343735, 22316670653, 74543382379, 74555026328, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207933 := by decide +kernel

def plan : Schedule 22313343735 22316670653 74543382379 74555026328 :=
  .leaf slice bounds.1

end Direct300.S6403
