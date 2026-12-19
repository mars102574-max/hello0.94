import Direct300.Schedule

namespace Direct300.S7311

def slice : Slice := ⟨25325341454, 25328649327, 85116088440, 85127732389, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206743 := by decide +kernel

def plan : Schedule 25325341454 25328649327 85116088440 85127732389 :=
  .leaf slice bounds.1

end Direct300.S7311
