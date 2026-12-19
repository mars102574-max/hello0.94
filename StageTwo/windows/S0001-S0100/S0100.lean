import Direct300.Schedule

namespace Direct300.S0100

def slice : Slice := ⟨425040806, 429206189, 1152022025, 1163977974, 11955949⟩

theorem bounds : slice.Valid ∧ slice.pages = 260337 := by decide +kernel

def plan : Schedule 425040806 429206189 1152022025 1163977974 :=
  .leaf slice bounds.1

end Direct300.S0100
