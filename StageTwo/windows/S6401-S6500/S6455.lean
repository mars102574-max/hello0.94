import Direct300.Schedule

namespace Direct300.S6455

def slice : Slice := ⟨22486313669, 22489639420, 75148867747, 75160511698, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207860 := by decide +kernel

def plan : Schedule 22486313669 22489639420 75148867747 75160511698 :=
  .leaf slice bounds.1

end Direct300.S6455
