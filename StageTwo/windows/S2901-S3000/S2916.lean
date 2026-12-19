import Direct300.Schedule

namespace Direct300.S2916

def slice : Slice := ⟨10535852144, 10539296899, 33939388468, 33951033478, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215298 := by decide +kernel

def plan : Schedule 10535852144 10539296899 33939388468 33951033478 :=
  .leaf slice bounds.1

end Direct300.S2916
