import Direct300.Schedule

namespace Direct300.S6825

def slice : Slice := ⟨23715345802, 23718663527, 79457129029, 79468772976, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207358 := by decide +kernel

def plan : Schedule 23715345802 23718663527 79457129029 79468772976 :=
  .leaf slice bounds.1

end Direct300.S6825
