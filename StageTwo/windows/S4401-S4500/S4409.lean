import Direct300.Schedule

namespace Direct300.S4409

def slice : Slice := ⟨15628528654, 15631910325, 51325347265, 51336991213, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211355 := by decide +kernel

def plan : Schedule 15628528654 15631910325 51325347265 51336991213 :=
  .leaf slice bounds.1

end Direct300.S4409
