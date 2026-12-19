import Direct300.Schedule

namespace Direct300.S7058

def slice : Slice := ⟨24487813871, 24491126781, 82170169242, 82181813190, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207057 := by decide +kernel

def plan : Schedule 24487813871 24491126781 82170169242 82181813190 :=
  .leaf slice bounds.1

end Direct300.S7058
