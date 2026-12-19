import Direct300.Schedule

namespace Direct300.S6203

def slice : Slice := ⟨21647501476, 21650832984, 72214592498, 72226236449, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208220 := by decide +kernel

def plan : Schedule 21647501476 21650832984 72214592498 72226236449 :=
  .leaf slice bounds.1

end Direct300.S6203
