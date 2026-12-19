import Direct300.Schedule

namespace Direct300.S6103

def slice : Slice := ⟨21314232126, 21317565989, 71050197556, 71061841507, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208367 := by decide +kernel

def plan : Schedule 21314232126 21317565989 71050197556 71061841507 :=
  .leaf slice bounds.1

end Direct300.S6103
