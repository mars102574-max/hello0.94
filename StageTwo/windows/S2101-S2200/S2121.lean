import Direct300.Schedule

namespace Direct300.S2121

def slice : Slice := ⟨7778551409, 7782046074, 24681605975, 24693250983, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218417 := by decide +kernel

def plan : Schedule 7778551409 7782046074 24681605975 24693250983 :=
  .leaf slice bounds.1

end Direct300.S2121
