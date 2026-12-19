import Direct300.Schedule

namespace Direct300.S1043

def slice : Slice := ⟨3957066964, 3960674119, 12130254821, 12141886791, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225448 := by decide +kernel

def plan : Schedule 3957066964 3960674119 12130254821 12141886791 :=
  .leaf slice bounds.1

end Direct300.S1043
