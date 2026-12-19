import Direct300.Schedule

namespace Direct300.S2089

def slice : Slice := ⟨7666682308, 7670179392, 24308965671, 24320610680, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218568 := by decide +kernel

def plan : Schedule 7666682308 7670179392 24308965671 24320610680 :=
  .leaf slice bounds.1

end Direct300.S2089
