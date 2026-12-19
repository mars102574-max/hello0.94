import Direct300.Schedule

namespace Direct300.S9008

def slice : Slice := ⟨30912800032, 30916078356, 104875870582, 104887514530, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204896 := by decide +kernel

def plan : Schedule 30912800032 30916078356 104875870582 104887514530 :=
  .leaf slice bounds.1

end Direct300.S9008
