import Direct300.Schedule

namespace Direct300.S1765

def slice : Slice := ⟨6529367020, 6532891144, 20535982617, 20547627625, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220258 := by decide +kernel

def plan : Schedule 6529367020 6532891144 20535982617 20547627625 :=
  .leaf slice bounds.1

end Direct300.S1765
