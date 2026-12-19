import Direct300.Schedule

namespace Direct300.S1997

def slice : Slice := ⟨7344619084, 7348123355, 23237624803, 23249269814, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219017 := by decide +kernel

def plan : Schedule 7344619084 7348123355 23237624803 23249269814 :=
  .leaf slice bounds.1

end Direct300.S1997
