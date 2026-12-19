import Direct300.Schedule

namespace Direct300.S1478

def slice : Slice := ⟨5513912926, 5517465968, 17193864912, 17205509919, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 222066 := by decide +kernel

def plan : Schedule 5513912926 5517465968 17193864912 17205509919 :=
  .leaf slice bounds.1

end Direct300.S1478
