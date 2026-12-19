import Direct300.Schedule

namespace Direct300.S2104

def slice : Slice := ⟨7719130591, 7722626537, 24483640812, 24495285823, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218497 := by decide +kernel

def plan : Schedule 7719130591 7722626537 24483640812 24495285823 :=
  .leaf slice bounds.1

end Direct300.S2104
