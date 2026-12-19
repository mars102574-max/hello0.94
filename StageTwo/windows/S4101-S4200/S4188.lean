import Direct300.Schedule

namespace Direct300.S4188

def slice : Slice := ⟨14880277710, 14883667376, 48751840460, 48763485472, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211855 := by decide +kernel

def plan : Schedule 14880277710 14883667376 48751840460 48763485472 :=
  .leaf slice bounds.1

end Direct300.S4188
