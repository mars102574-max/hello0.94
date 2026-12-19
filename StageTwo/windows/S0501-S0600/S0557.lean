import Direct300.Schedule

namespace Direct300.S0557

def slice : Slice := ⟨2180399408, 2184115810, 6477117585, 6488749555, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232276 := by decide +kernel

def plan : Schedule 2180399408 2184115810 6477117585 6488749555 :=
  .leaf slice bounds.1

end Direct300.S0557
