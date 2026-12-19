import Direct300.Schedule

namespace Direct300.S5121

def slice : Slice := ⟨18028180583, 18031540076, 59615839241, 59627483189, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209969 := by decide +kernel

def plan : Schedule 18028180583 18031540076 59615839241 59627483189 :=
  .leaf slice bounds.1

end Direct300.S5121
