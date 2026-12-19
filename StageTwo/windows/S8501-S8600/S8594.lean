import Direct300.Schedule

namespace Direct300.S8594

def slice : Slice := ⟨29554212743, 29557497683, 100055275527, 100066919478, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205309 := by decide +kernel

def plan : Schedule 29554212743 29557497683 100055275527 100066919478 :=
  .leaf slice bounds.1

end Direct300.S8594
