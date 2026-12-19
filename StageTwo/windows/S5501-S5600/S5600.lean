import Direct300.Schedule

namespace Direct300.S5600

def slice : Slice := ⟨19634193393, 19637539774, 65193291007, 65204934956, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209149 := by decide +kernel

def plan : Schedule 19634193393 19637539774 65193291007 65204934956 :=
  .leaf slice bounds.1

end Direct300.S5600
