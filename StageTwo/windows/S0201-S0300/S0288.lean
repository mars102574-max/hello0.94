import Direct300.Schedule

namespace Direct300.S0288

def slice : Slice := ⟨1165114396, 1168962304, 3344891938, 3356552205, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 240495 := by decide +kernel

def plan : Schedule 1165114396 1168962304 3344891938 3356552205 :=
  .leaf slice bounds.1

end Direct300.S0288
