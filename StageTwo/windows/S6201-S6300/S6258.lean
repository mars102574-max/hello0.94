import Direct300.Schedule

namespace Direct300.S6258

def slice : Slice := ⟨21830699835, 21834030065, 72855009716, 72866653666, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208140 := by decide +kernel

def plan : Schedule 21830699835 21834030065 72855009716 72866653666 :=
  .leaf slice bounds.1

end Direct300.S6258
