import Direct300.Schedule

namespace Direct300.S6163

def slice : Slice := ⟨21514221984, 21517554429, 71748834522, 71760478473, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208278 := by decide +kernel

def plan : Schedule 21514221984 21517554429 71748834522 71760478473 :=
  .leaf slice bounds.1

end Direct300.S6163
