import Direct300.Schedule

namespace Direct300.S5915

def slice : Slice := ⟨20687038999, 20690377405, 68861135069, 68872779018, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208651 := by decide +kernel

def plan : Schedule 20687038999 20690377405 68861135069 68872779018 :=
  .leaf slice bounds.1

end Direct300.S5915
