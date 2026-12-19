import Direct300.Schedule

namespace Direct300.S4496

def slice : Slice := ⟨15922608445, 15925987205, 52338370863, 52350014811, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211173 := by decide +kernel

def plan : Schedule 15922608445 15925987205 52338370863 52350014811 :=
  .leaf slice bounds.1

end Direct300.S4496
