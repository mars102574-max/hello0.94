import Direct300.Schedule

namespace Direct300.S6824

def slice : Slice := ⟨23712028055, 23715345802, 79445485078, 79457129029, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207360 := by decide +kernel

def plan : Schedule 23712028055 23715345802 79445485078 79457129029 :=
  .leaf slice bounds.1

end Direct300.S6824
