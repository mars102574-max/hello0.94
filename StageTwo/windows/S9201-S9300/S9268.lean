import Direct300.Schedule

namespace Direct300.S9268

def slice : Slice := ⟨31764645213, 31767919549, 107903297427, 107914941377, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204646 := by decide +kernel

def plan : Schedule 31764645213 31767919549 107903297427 107914941377 :=
  .leaf slice bounds.1

end Direct300.S9268
