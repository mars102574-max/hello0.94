import Direct300.Schedule

namespace Direct300.S7187

def slice : Slice := ⟨24915012843, 24918323161, 83672238714, 83683882663, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206895 := by decide +kernel

def plan : Schedule 24915012843 24918323161 83672238714 83683882663 :=
  .leaf slice bounds.1

end Direct300.S7187
