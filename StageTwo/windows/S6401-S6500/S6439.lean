import Direct300.Schedule

namespace Direct300.S6439

def slice : Slice := ⟨22433098615, 22436424724, 74962564557, 74974208506, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207882 := by decide +kernel

def plan : Schedule 22433098615 22436424724 74962564557 74974208506 :=
  .leaf slice bounds.1

end Direct300.S6439
