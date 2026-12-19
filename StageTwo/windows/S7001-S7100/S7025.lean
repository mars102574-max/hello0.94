import Direct300.Schedule

namespace Direct300.S7025

def slice : Slice := ⟨24378476426, 24381790008, 81785918909, 81797562859, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207099 := by decide +kernel

def plan : Schedule 24378476426 24381790008 81785918909 81797562859 :=
  .leaf slice bounds.1

end Direct300.S7025
