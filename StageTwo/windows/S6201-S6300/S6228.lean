import Direct300.Schedule

namespace Direct300.S6228

def slice : Slice := ⟨21730782172, 21734113097, 72505691233, 72517335182, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208183 := by decide +kernel

def plan : Schedule 21730782172 21734113097 72505691233 72517335182 :=
  .leaf slice bounds.1

end Direct300.S6228
