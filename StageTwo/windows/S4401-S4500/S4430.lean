import Direct300.Schedule

namespace Direct300.S4430

def slice : Slice := ⟨15699536664, 15702917627, 51569870202, 51581514150, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211311 := by decide +kernel

def plan : Schedule 15699536664 15702917627 51569870202 51581514150 :=
  .leaf slice bounds.1

end Direct300.S4430
