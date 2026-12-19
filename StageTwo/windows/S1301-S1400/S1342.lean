import Direct300.Schedule

namespace Direct300.S1342

def slice : Slice := ⟨5029627187, 5033196156, 15610143628, 15621788637, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223061 := by decide +kernel

def plan : Schedule 5029627187 5033196156 15610143628 15621788637 :=
  .leaf slice bounds.1

end Direct300.S1342
