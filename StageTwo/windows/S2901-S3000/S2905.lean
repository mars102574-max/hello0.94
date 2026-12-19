import Direct300.Schedule

namespace Direct300.S2905

def slice : Slice := ⟨10497956336, 10501401675, 33811293365, 33822938373, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215334 := by decide +kernel

def plan : Schedule 10497956336 10501401675 33811293365 33822938373 :=
  .leaf slice bounds.1

end Direct300.S2905
