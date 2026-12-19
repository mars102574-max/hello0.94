import Direct300.Schedule

namespace Direct300.S0998

def slice : Slice := ⟨3794574371, 3798189003, 11606816187, 11618448157, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225915 := by decide +kernel

def plan : Schedule 3794574371 3798189003 11606816187 11618448157 :=
  .leaf slice bounds.1

end Direct300.S0998
