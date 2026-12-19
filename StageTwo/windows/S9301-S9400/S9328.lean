import Direct300.Schedule

namespace Direct300.S9328

def slice : Slice := ⟨31961078704, 31964352137, 108601934391, 108613578339, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204590 := by decide +kernel

def plan : Schedule 31961078704 31964352137 108601934391 108613578339 :=
  .leaf slice bounds.1

end Direct300.S9328
