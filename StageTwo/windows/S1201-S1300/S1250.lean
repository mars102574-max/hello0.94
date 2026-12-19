import Direct300.Schedule

namespace Direct300.S1250

def slice : Slice := ⟨4700740021, 4704320797, 14538802761, 14550447769, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223799 := by decide +kernel

def plan : Schedule 4700740021 4704320797 14538802761 14550447769 :=
  .leaf slice bounds.1

end Direct300.S1250
