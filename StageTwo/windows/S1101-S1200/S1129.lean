import Direct300.Schedule

namespace Direct300.S1129

def slice : Slice := ⟨4266706351, 4270300150, 13130604205, 13142236178, 11631973⟩

theorem bounds : slice.Valid ∧ slice.pages = 224613 := by decide +kernel

def plan : Schedule 4266706351 4270300150 13130604205 13142236178 :=
  .leaf slice bounds.1

end Direct300.S1129
