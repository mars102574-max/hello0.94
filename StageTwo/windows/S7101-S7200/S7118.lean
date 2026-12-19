import Direct300.Schedule

namespace Direct300.S7118

def slice : Slice := ⟨24686552677, 24689864375, 82868806206, 82880450155, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206982 := by decide +kernel

def plan : Schedule 24686552677 24689864375 82868806206 82880450155 :=
  .leaf slice bounds.1

end Direct300.S7118
