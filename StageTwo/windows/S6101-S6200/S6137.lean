import Direct300.Schedule

namespace Direct300.S6137

def slice : Slice := ⟨21427570157, 21430903215, 71446091836, 71457735788, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208317 := by decide +kernel

def plan : Schedule 21427570157 21430903215 71446091836 71457735788 :=
  .leaf slice bounds.1

end Direct300.S6137
