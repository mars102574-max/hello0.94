import Direct300.Schedule

namespace Direct300.S1988

def slice : Slice := ⟨7313077040, 7316582033, 23132819720, 23144464729, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219063 := by decide +kernel

def plan : Schedule 7313077040 7316582033 23132819720 23144464729 :=
  .leaf slice bounds.1

end Direct300.S1988
