import Direct300.Schedule

namespace Direct300.S2090

def slice : Slice := ⟨7670179392, 7673676401, 24320610680, 24332255691, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218564 := by decide +kernel

def plan : Schedule 7670179392 7673676401 24320610680 24332255691 :=
  .leaf slice bounds.1

end Direct300.S2090
