import Direct300.Schedule

namespace Direct300.S8364

def slice : Slice := ⟨28798236886, 28801525652, 97377167164, 97388811115, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205548 := by decide +kernel

def plan : Schedule 28798236886 28801525652 97377167164 97388811115 :=
  .leaf slice bounds.1

end Direct300.S8364
