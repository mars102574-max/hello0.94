import Direct300.Schedule

namespace Direct300.S9214

def slice : Slice := ⟨31587808585, 31591083739, 107274524160, 107286168107, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204698 := by decide +kernel

def plan : Schedule 31587808585 31591083739 107274524160 107286168107 :=
  .leaf slice bounds.1

end Direct300.S9214
