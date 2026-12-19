import Direct300.Schedule

namespace Direct300.S9127

def slice : Slice := ⟨31302811766, 31306088249, 106261500561, 106273144508, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204781 := by decide +kernel

def plan : Schedule 31302811766 31306088249 106261500561 106273144508 :=
  .leaf slice bounds.1

end Direct300.S9127
