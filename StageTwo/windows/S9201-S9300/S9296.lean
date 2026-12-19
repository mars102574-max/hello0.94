import Direct300.Schedule

namespace Direct300.S9296

def slice : Slice := ⟨31856320920, 31859594834, 108229328011, 108240971960, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204620 := by decide +kernel

def plan : Schedule 31856320920 31859594834 108229328011 108240971960 :=
  .leaf slice bounds.1

end Direct300.S9296
