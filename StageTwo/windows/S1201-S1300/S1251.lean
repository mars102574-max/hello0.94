import Direct300.Schedule

namespace Direct300.S1251

def slice : Slice := ⟨4704320797, 4707901440, 14550447769, 14562092780, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223791 := by decide +kernel

def plan : Schedule 4704320797 4707901440 14550447769 14562092780 :=
  .leaf slice bounds.1

end Direct300.S1251
