import Direct300.Schedule

namespace Direct300.S0383

def slice : Slice := ⟨1527996620, 1531790581, 4452617235, 4464277501, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 237123 := by decide +kernel

def plan : Schedule 1527996620 1531790581 4452617235 4464277501 :=
  .leaf slice bounds.1

end Direct300.S0383
