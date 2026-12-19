import Direct300.Schedule

namespace Direct300.S5815

def slice : Slice := ⟨20353073486, 20356414373, 67696740128, 67708384078, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208806 := by decide +kernel

def plan : Schedule 20353073486 20356414373 67696740128 67708384078 :=
  .leaf slice bounds.1

end Direct300.S5815
