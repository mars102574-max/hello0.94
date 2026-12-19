import Direct300.Schedule

namespace Direct300.S6478

def slice : Slice := ⟨22562800285, 22566125522, 75416678586, 75428322534, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207828 := by decide +kernel

def plan : Schedule 22562800285 22566125522 75416678586 75428322534 :=
  .leaf slice bounds.1

end Direct300.S6478
