import Direct300.Schedule

namespace Direct300.S6984

def slice : Slice := ⟨24242601977, 24245916397, 81308516985, 81320160933, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207152 := by decide +kernel

def plan : Schedule 24242601977 24245916397 81308516985 81320160933 :=
  .leaf slice bounds.1

end Direct300.S6984
