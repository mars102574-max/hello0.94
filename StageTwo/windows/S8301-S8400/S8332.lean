import Direct300.Schedule

namespace Direct300.S8332

def slice : Slice := ⟨28692987458, 28696276765, 97004560782, 97016204731, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205582 := by decide +kernel

def plan : Schedule 28692987458 28696276765 97004560782 97016204731 :=
  .leaf slice bounds.1

end Direct300.S8332
