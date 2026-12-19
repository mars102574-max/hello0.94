import Direct300.Schedule

namespace Direct300.S5527

def slice : Slice := ⟨19389836746, 19393185046, 64343282698, 64354926651, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209269 := by decide +kernel

def plan : Schedule 19389836746 19393185046 64343282698 64354926651 :=
  .leaf slice bounds.1

end Direct300.S5527
