import Direct300.Schedule

namespace Direct300.S1813

def slice : Slice := ⟨6698422656, 6701942448, 21094943068, 21106588079, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219987 := by decide +kernel

def plan : Schedule 6698422656 6701942448 21094943068 21106588079 :=
  .leaf slice bounds.1

end Direct300.S1813
