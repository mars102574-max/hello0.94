import Direct300.Schedule

namespace Direct300.S2105

def slice : Slice := ⟨7722626537, 7726122407, 24495285823, 24506930832, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218492 := by decide +kernel

def plan : Schedule 7722626537 7726122407 24495285823 24506930832 :=
  .leaf slice bounds.1

end Direct300.S2105
