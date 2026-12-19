import Direct300.Schedule

namespace Direct300.S5304

def slice : Slice := ⟨18642495257, 18645849590, 61746681982, 61758325932, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209646 := by decide +kernel

def plan : Schedule 18642495257 18645849590 61746681982 61758325932 :=
  .leaf slice bounds.1

end Direct300.S5304
