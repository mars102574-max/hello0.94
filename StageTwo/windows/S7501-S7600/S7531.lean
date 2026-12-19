import Direct300.Schedule

namespace Direct300.S7531

def slice : Slice := ⟨26052608036, 26055911681, 87677757309, 87689401259, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206478 := by decide +kernel

def plan : Schedule 26052608036 26055911681 87677757309 87689401259 :=
  .leaf slice bounds.1

end Direct300.S7531
