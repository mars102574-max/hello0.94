import Direct300.Schedule

namespace Direct300.S4369

def slice : Slice := ⟨15493233357, 15496616696, 50859587169, 50871232179, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211459 := by decide +kernel

def plan : Schedule 15493233357 15496616696 50859587169 50871232179 :=
  .leaf slice bounds.1

end Direct300.S4369
