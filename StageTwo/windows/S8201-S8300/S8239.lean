import Direct300.Schedule

namespace Direct300.S8239

def slice : Slice := ⟨28387007504, 28390298397, 95921673488, 95933317436, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205681 := by decide +kernel

def plan : Schedule 28387007504 28390298397 95921673488 95933317436 :=
  .leaf slice bounds.1

end Direct300.S8239
