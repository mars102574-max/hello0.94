import Direct300.Schedule

namespace Direct300.S7103

def slice : Slice := ⟨24636874788, 24640186788, 82694146962, 82705790911, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207000 := by decide +kernel

def plan : Schedule 24636874788 24640186788 82694146962 82705790911 :=
  .leaf slice bounds.1

end Direct300.S7103
