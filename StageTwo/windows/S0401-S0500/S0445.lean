import Direct300.Schedule

namespace Direct300.S0445

def slice : Slice := ⟨1761957796, 1765714865, 5174336989, 5185968957, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 234817 := by decide +kernel

def plan : Schedule 1761957796 1765714865 5174336989 5185968957 :=
  .leaf slice bounds.1

end Direct300.S0445
