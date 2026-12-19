import Direct300.Schedule

namespace Direct300.S6985

def slice : Slice := ⟨24245916397, 24249230797, 81320160933, 81331804881, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207150 := by decide +kernel

def plan : Schedule 24245916397 24249230797 81320160933 81331804881 :=
  .leaf slice bounds.1

end Direct300.S6985
