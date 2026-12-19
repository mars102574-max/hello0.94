import Direct300.Schedule

namespace Direct300.S6454

def slice : Slice := ⟨22482987896, 22486313669, 75137223798, 75148867747, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207861 := by decide +kernel

def plan : Schedule 22482987896 22486313669 75137223798 75148867747 :=
  .leaf slice bounds.1

end Direct300.S6454
