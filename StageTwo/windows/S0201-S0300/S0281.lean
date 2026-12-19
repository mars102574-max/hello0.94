import Direct300.Schedule

namespace Direct300.S0281

def slice : Slice := ⟨1138160204, 1142012840, 3263270074, 3274930341, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 240790 := by decide +kernel

def plan : Schedule 1138160204 1142012840 3263270074 3274930341 :=
  .leaf slice bounds.1

end Direct300.S0281
