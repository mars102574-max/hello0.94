import Direct300.Schedule

namespace Direct300.S2733

def slice : Slice := ⟨9904548337, 9908003141, 31808351741, 31819996753, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215926 := by decide +kernel

def plan : Schedule 9904548337 9908003141 31808351741 31819996753 :=
  .leaf slice bounds.1

end Direct300.S2733
