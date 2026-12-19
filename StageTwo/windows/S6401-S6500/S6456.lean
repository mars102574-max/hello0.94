import Direct300.Schedule

namespace Direct300.S6456

def slice : Slice := ⟨22489639420, 22492965148, 75160511698, 75172155646, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207858 := by decide +kernel

def plan : Schedule 22489639420 22492965148 75160511698 75172155646 :=
  .leaf slice bounds.1

end Direct300.S6456
