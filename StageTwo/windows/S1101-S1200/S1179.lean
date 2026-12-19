import Direct300.Schedule

namespace Direct300.S1179

def slice : Slice := ⟨4446216837, 4449803370, 13712202689, 13723834658, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224159 := by decide +kernel

def plan : Schedule 4446216837 4449803370 13712202689 13723834658 :=
  .leaf slice bounds.1

end Direct300.S1179
