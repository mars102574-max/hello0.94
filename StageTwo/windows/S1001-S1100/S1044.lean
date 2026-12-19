import Direct300.Schedule

namespace Direct300.S1044

def slice : Slice := ⟨3960674119, 3964281112, 12141886791, 12153518761, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225438 := by decide +kernel

def plan : Schedule 3960674119 3964281112 12141886791 12153518761 :=
  .leaf slice bounds.1

end Direct300.S1044
