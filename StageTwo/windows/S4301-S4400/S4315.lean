import Direct300.Schedule

namespace Direct300.S4315

def slice : Slice := ⟨15310482099, 15313867295, 50230756657, 50242401667, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211575 := by decide +kernel

def plan : Schedule 15310482099 15313867295 50230756657 50242401667 :=
  .leaf slice bounds.1

end Direct300.S4315
