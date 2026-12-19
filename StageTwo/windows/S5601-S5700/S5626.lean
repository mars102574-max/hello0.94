import Direct300.Schedule

namespace Direct300.S5626

def slice : Slice := ⟨19721190849, 19724536554, 65496033691, 65507677640, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209107 := by decide +kernel

def plan : Schedule 19721190849 19724536554 65496033691 65507677640 :=
  .leaf slice bounds.1

end Direct300.S5626
