import Direct300.Schedule

namespace Direct300.S2575

def slice : Slice := ⟨9357959289, 9361423376, 29968440254, 29980085263, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216506 := by decide +kernel

def plan : Schedule 9357959289 9361423376 29968440254 29980085263 :=
  .leaf slice bounds.1

end Direct300.S2575
