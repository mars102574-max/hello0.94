import Direct300.Schedule

namespace Direct300.S2533

def slice : Slice := ⟨9212412501, 9215879160, 29479349858, 29490994867, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216667 := by decide +kernel

def plan : Schedule 9212412501 9215879160 29479349858 29490994867 :=
  .leaf slice bounds.1

end Direct300.S2533
