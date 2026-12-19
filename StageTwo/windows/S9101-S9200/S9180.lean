import Direct300.Schedule

namespace Direct300.S9180

def slice : Slice := ⟨31476444280, 31479719952, 106878629879, 106890273827, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204730 := by decide +kernel

def plan : Schedule 31476444280 31479719952 106878629879 106890273827 :=
  .leaf slice bounds.1

end Direct300.S9180
