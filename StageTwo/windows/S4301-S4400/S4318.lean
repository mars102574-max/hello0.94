import Direct300.Schedule

namespace Direct300.S4318

def slice : Slice := ⟨15320637584, 15324022676, 50265691688, 50277336697, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211569 := by decide +kernel

def plan : Schedule 15320637584 15324022676 50265691688 50277336697 :=
  .leaf slice bounds.1

end Direct300.S4318
