import Direct300.Schedule

namespace Direct300.S7203

def slice : Slice := ⟨24967975544, 24971285544, 83858541902, 83870185852, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206875 := by decide +kernel

def plan : Schedule 24967975544 24971285544 83858541902 83870185852 :=
  .leaf slice bounds.1

end Direct300.S7203
