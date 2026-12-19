import Direct300.Schedule

namespace Direct300.S7666

def slice : Slice := ⟨26498430053, 26501731168, 89249690480, 89261334428, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206320 := by decide +kernel

def plan : Schedule 26498430053 26501731168 89249690480 89261334428 :=
  .leaf slice bounds.1

end Direct300.S7666
