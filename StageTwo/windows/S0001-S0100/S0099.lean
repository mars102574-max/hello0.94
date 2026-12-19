import Direct300.Schedule

namespace Direct300.S0099

def slice : Slice := ⟨420873158, 425040806, 1140066076, 1152022025, 11955949⟩

theorem bounds : slice.Valid ∧ slice.pages = 260478 := by decide +kernel

def plan : Schedule 420873158 425040806 1140066076 1152022025 :=
  .leaf slice bounds.1

end Direct300.S0099
