import Direct300.Schedule

namespace Direct300.S8669

def slice : Slice := ⟨29800537861, 29803821577, 100928571733, 100940215683, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205233 := by decide +kernel

def plan : Schedule 29800537861 29803821577 100928571733 100940215683 :=
  .leaf slice bounds.1

end Direct300.S8669
