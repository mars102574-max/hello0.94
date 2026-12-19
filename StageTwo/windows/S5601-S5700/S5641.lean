import Direct300.Schedule

namespace Direct300.S5641

def slice : Slice := ⟨19771373702, 19774719018, 65670692932, 65682336881, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209083 := by decide +kernel

def plan : Schedule 19771373702 19774719018 65670692932 65682336881 :=
  .leaf slice bounds.1

end Direct300.S5641
