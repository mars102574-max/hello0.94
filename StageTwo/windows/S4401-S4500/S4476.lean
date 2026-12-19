import Direct300.Schedule

namespace Direct300.S4476

def slice : Slice := ⟨15855026273, 15858405698, 52105491873, 52117135825, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211215 := by decide +kernel

def plan : Schedule 15855026273 15858405698 52105491873 52117135825 :=
  .leaf slice bounds.1

end Direct300.S4476
