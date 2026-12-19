import Direct300.Schedule

namespace Direct300.S2193

def slice : Slice := ⟨8029977994, 8033467359, 25520046651, 25531691662, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218086 := by decide +kernel

def plan : Schedule 8029977994 8033467359 25520046651 25531691662 :=
  .leaf slice bounds.1

end Direct300.S2193
