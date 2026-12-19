import Direct300.Schedule

namespace Direct300.S7106

def slice : Slice := ⟨24646810728, 24650122668, 82729078810, 82740722761, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206997 := by decide +kernel

def plan : Schedule 24646810728 24650122668 82729078810 82740722761 :=
  .leaf slice bounds.1

end Direct300.S7106
