import Direct300.Schedule

namespace Direct300.S1462

def slice : Slice := ⟨5457049069, 5460603900, 17007544760, 17019189768, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222177 := by decide +kernel

def plan : Schedule 5457049069 5460603900 17007544760 17019189768 :=
  .leaf slice bounds.1

end Direct300.S1462
