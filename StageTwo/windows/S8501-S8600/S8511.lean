import Direct300.Schedule

namespace Direct300.S8511

def slice : Slice := ⟨29281505413, 29284791720, 99088827728, 99100471677, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205395 := by decide +kernel

def plan : Schedule 29281505413 29284791720 99088827728 99100471677 :=
  .leaf slice bounds.1

end Direct300.S8511
