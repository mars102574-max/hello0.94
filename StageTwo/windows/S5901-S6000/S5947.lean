import Direct300.Schedule

namespace Direct300.S5947

def slice : Slice := ⟨20793855825, 20797193446, 69233741451, 69245385399, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208602 := by decide +kernel

def plan : Schedule 20793855825 20797193446 69233741451 69245385399 :=
  .leaf slice bounds.1

end Direct300.S5947
