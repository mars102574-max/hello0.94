import Direct300.Schedule

namespace Direct300.S6558

def slice : Slice := ⟨22828749207, 22832072674, 76348194538, 76359838486, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207717 := by decide +kernel

def plan : Schedule 22828749207 22832072674 76348194538 76359838486 :=
  .leaf slice bounds.1

end Direct300.S6558
