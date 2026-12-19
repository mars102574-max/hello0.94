import Direct300.Schedule

namespace Direct300.S4914

def slice : Slice := ⟨17332137380, 17335502957, 57205541716, 57217185662, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210349 := by decide +kernel

def plan : Schedule 17332137380 17335502957 57205541716 57217185662 :=
  .leaf slice bounds.1

end Direct300.S4914
