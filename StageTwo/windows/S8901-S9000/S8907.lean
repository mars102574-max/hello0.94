import Direct300.Schedule

namespace Direct300.S8907

def slice : Slice := ⟨30581608706, 30584888614, 103699831689, 103711475642, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 204995 := by decide +kernel

def plan : Schedule 30581608706 30584888614 103699831689 103711475642 :=
  .leaf slice bounds.1

end Direct300.S8907
