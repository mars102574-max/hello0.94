import Direct300.Schedule

namespace Direct300.S4096

def slice : Slice := ⟨14568274257, 14571667253, 47680499593, 47692144603, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212063 := by decide +kernel

def plan : Schedule 14568274257 14571667253 47680499593 47692144603 :=
  .leaf slice bounds.1

end Direct300.S4096
