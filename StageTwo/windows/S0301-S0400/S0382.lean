import Direct300.Schedule

namespace Direct300.S0382

def slice : Slice := ⟨1524202171, 1527996620, 4440956969, 4452617235, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 237154 := by decide +kernel

def plan : Schedule 1524202171 1527996620 4440956969 4452617235 :=
  .leaf slice bounds.1

end Direct300.S0382
