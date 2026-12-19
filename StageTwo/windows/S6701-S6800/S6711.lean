import Direct300.Schedule

namespace Direct300.S6711

def slice : Slice := ⟨23336986295, 23340306442, 78129718794, 78141362745, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207510 := by decide +kernel

def plan : Schedule 23336986295 23340306442 78129718794 78141362745 :=
  .leaf slice bounds.1

end Direct300.S6711
