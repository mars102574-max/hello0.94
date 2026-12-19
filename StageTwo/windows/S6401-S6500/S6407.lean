import Direct300.Schedule

namespace Direct300.S6407

def slice : Slice := ⟨22326651273, 22329978101, 74589958176, 74601602125, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207927 := by decide +kernel

def plan : Schedule 22326651273 22329978101 74589958176 74601602125 :=
  .leaf slice bounds.1

end Direct300.S6407
