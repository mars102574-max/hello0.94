import Direct300.Schedule

namespace Direct300.S4266

def slice : Slice := ⟨15144564901, 15147951804, 49660151197, 49671796206, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211682 := by decide +kernel

def plan : Schedule 15144564901 15147951804 49660151197 49671796206 :=
  .leaf slice bounds.1

end Direct300.S4266
