import Direct300.Schedule

namespace Direct300.S1689

def slice : Slice := ⟨6261261285, 6264792538, 19650961899, 19662606908, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220704 := by decide +kernel

def plan : Schedule 6261261285 6264792538 19650961899 19662606908 :=
  .leaf slice bounds.1

end Direct300.S1689
