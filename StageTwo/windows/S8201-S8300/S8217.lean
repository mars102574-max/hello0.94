import Direct300.Schedule

namespace Direct300.S8217

def slice : Slice := ⟨28314603508, 28317894779, 95665506602, 95677150550, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205705 := by decide +kernel

def plan : Schedule 28314603508 28317894779 95665506602 95677150550 :=
  .leaf slice bounds.1

end Direct300.S8217
