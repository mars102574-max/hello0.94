import Direct300.Schedule

namespace Direct300.S1479

def slice : Slice := ⟨5517465968, 5521018900, 17205509919, 17217154930, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222059 := by decide +kernel

def plan : Schedule 5517465968 5521018900 17205509919 17217154930 :=
  .leaf slice bounds.1

end Direct300.S1479
