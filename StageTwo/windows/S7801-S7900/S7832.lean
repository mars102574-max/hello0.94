import Direct300.Schedule

namespace Direct300.S7832

def slice : Slice := ⟨27046163071, 27049461142, 91182586079, 91194230029, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206130 := by decide +kernel

def plan : Schedule 27046163071 27049461142 91182586079 91194230029 :=
  .leaf slice bounds.1

end Direct300.S7832
