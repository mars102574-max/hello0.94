import Direct300.Schedule

namespace Direct300.S6005

def slice : Slice := ⟨20987397633, 20990733845, 69909090516, 69920734467, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208514 := by decide +kernel

def plan : Schedule 20987397633 20990733845 69909090516 69920734467 :=
  .leaf slice bounds.1

end Direct300.S6005
