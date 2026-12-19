import Direct300.Schedule

namespace Direct300.S8317

def slice : Slice := ⟨28643645817, 28646935379, 96829901540, 96841545492, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205598 := by decide +kernel

def plan : Schedule 28643645817 28646935379 96829901540 96841545492 :=
  .leaf slice bounds.1

end Direct300.S8317
