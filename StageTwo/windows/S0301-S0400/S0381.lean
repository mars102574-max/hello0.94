import Direct300.Schedule

namespace Direct300.S0381

def slice : Slice := ⟨1520407233, 1524202171, 4429296703, 4440956969, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 237184 := by decide +kernel

def plan : Schedule 1520407233 1524202171 4429296703 4440956969 :=
  .leaf slice bounds.1

end Direct300.S0381
