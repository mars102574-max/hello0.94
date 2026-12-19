import Direct300.Schedule

namespace Direct300.S8531

def slice : Slice := ⟨29347228414, 29350514391, 99321706714, 99333350665, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205374 := by decide +kernel

def plan : Schedule 29347228414 29350514391 99321706714 99333350665 :=
  .leaf slice bounds.1

end Direct300.S8531
