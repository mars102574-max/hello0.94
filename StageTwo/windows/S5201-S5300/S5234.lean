import Direct300.Schedule

namespace Direct300.S5234

def slice : Slice := ⟨18407622872, 18410979156, 60931605524, 60943249474, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209768 := by decide +kernel

def plan : Schedule 18407622872 18410979156 60931605524 60943249474 :=
  .leaf slice bounds.1

end Direct300.S5234
