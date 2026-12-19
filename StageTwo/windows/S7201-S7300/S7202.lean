import Direct300.Schedule

namespace Direct300.S7202

def slice : Slice := ⟨24964665525, 24967975544, 83846897956, 83858541902, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206877 := by decide +kernel

def plan : Schedule 24964665525 24967975544 83846897956 83858541902 :=
  .leaf slice bounds.1

end Direct300.S7202
