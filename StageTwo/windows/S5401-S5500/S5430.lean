import Direct300.Schedule

namespace Direct300.S5430

def slice : Slice := ⟨19064925135, 19068276026, 63213819607, 63225463558, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209431 := by decide +kernel

def plan : Schedule 19064925135 19068276026 63213819607 63225463558 :=
  .leaf slice bounds.1

end Direct300.S5430
