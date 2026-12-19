import Direct300.Schedule

namespace Direct300.S1240

def slice : Slice := ⟨4664924898, 4668507014, 14422352667, 14433997675, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223883 := by decide +kernel

def plan : Schedule 4664924898 4668507014 14422352667 14433997675 :=
  .leaf slice bounds.1

end Direct300.S1240
