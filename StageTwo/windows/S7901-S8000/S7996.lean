import Direct300.Schedule

namespace Direct300.S7996

def slice : Slice := ⟨27586806212, 27590101344, 93092193781, 93103837733, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205946 := by decide +kernel

def plan : Schedule 27586806212 27590101344 93092193781 93103837733 :=
  .leaf slice bounds.1

end Direct300.S7996
