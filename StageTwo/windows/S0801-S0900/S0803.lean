import Direct300.Schedule

namespace Direct300.S0803

def slice : Slice := ⟨3086209550, 3089861482, 9338582110, 9350214083, 11631973⟩

theorem bounds : slice.Valid ∧ slice.pages = 228246 := by decide +kernel

def plan : Schedule 3086209550 3089861482 9338582110 9350214083 :=
  .leaf slice bounds.1

end Direct300.S0803
