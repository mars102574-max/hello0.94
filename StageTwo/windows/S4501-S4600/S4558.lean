import Direct300.Schedule

namespace Direct300.S4558

def slice : Slice := ⟨16132029288, 16135406011, 53060295725, 53071939673, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211046 := by decide +kernel

def plan : Schedule 16132029288 16135406011 53060295725 53071939673 :=
  .leaf slice bounds.1

end Direct300.S4558
