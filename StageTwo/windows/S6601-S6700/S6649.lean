import Direct300.Schedule

namespace Direct300.S6649

def slice : Slice := ⟨23131095193, 23134416676, 77407793933, 77419437884, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207593 := by decide +kernel

def plan : Schedule 23131095193 23134416676 77407793933 77419437884 :=
  .leaf slice bounds.1

end Direct300.S6649
