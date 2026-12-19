import Direct300.Schedule

namespace Direct300.S6004

def slice : Slice := ⟨20984061397, 20987397633, 69897446567, 69909090516, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208515 := by decide +kernel

def plan : Schedule 20984061397 20987397633 69897446567 69909090516 :=
  .leaf slice bounds.1

end Direct300.S6004
