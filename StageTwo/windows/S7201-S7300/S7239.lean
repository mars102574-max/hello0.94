import Direct300.Schedule

namespace Direct300.S7239

def slice : Slice := ⟨25087123059, 25090432347, 84277724081, 84289368034, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206831 := by decide +kernel

def plan : Schedule 25087123059 25090432347 84277724081 84289368034 :=
  .leaf slice bounds.1

end Direct300.S7239
