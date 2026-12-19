import Direct300.Schedule

namespace Direct300.S9313

def slice : Slice := ⟨31911975409, 31915249067, 108427275151, 108438919099, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204604 := by decide +kernel

def plan : Schedule 31911975409 31915249067 108427275151 108438919099 :=
  .leaf slice bounds.1

end Direct300.S9313
