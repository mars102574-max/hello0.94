import Direct300.Schedule

namespace Direct300.S1295

def slice : Slice := ⟨4861744525, 4865319411, 15062828186, 15074473194, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223431 := by decide +kernel

def plan : Schedule 4861744525 4865319411 15062828186 15074473194 :=
  .leaf slice bounds.1

end Direct300.S1295
