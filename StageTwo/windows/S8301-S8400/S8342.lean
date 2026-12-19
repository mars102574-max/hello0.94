import Direct300.Schedule

namespace Direct300.S8342

def slice : Slice := ⟨28725879766, 28729168903, 97121000278, 97132644224, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205572 := by decide +kernel

def plan : Schedule 28725879766 28729168903 97121000278 97132644224 :=
  .leaf slice bounds.1

end Direct300.S8342
