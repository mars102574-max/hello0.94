import Direct300.Schedule

namespace Direct300.S1930

def slice : Slice := ⟨7109648303, 7113158038, 22457409170, 22469054180, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219359 := by decide +kernel

def plan : Schedule 7109648303 7113158038 22457409170 22469054180 :=
  .leaf slice bounds.1

end Direct300.S1930
