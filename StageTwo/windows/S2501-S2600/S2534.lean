import Direct300.Schedule

namespace Direct300.S2534

def slice : Slice := ⟨9215879160, 9219345757, 29490994867, 29502639875, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216663 := by decide +kernel

def plan : Schedule 9215879160 9219345757 29490994867 29502639875 :=
  .leaf slice bounds.1

end Direct300.S2534
