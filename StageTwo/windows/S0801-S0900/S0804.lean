import Direct300.Schedule

namespace Direct300.S0804

def slice : Slice := ⟨3089861482, 3093513197, 9350214083, 9361846050, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 228233 := by decide +kernel

def plan : Schedule 3089861482 3093513197 9350214083 9361846050 :=
  .leaf slice bounds.1

end Direct300.S0804
