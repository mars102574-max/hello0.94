import Direct300.Schedule

namespace Direct300.S5533

def slice : Slice := ⟨19409926146, 19413274286, 64413146397, 64424790344, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209259 := by decide +kernel

def plan : Schedule 19409926146 19413274286 64413146397 64424790344 :=
  .leaf slice bounds.1

end Direct300.S5533
