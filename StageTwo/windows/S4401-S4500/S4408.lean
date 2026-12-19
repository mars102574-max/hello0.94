import Direct300.Schedule

namespace Direct300.S4408

def slice : Slice := ⟨15625146948, 15628528654, 51313703313, 51325347265, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211357 := by decide +kernel

def plan : Schedule 15625146948 15628528654 51313703313 51325347265 :=
  .leaf slice bounds.1

end Direct300.S4408
