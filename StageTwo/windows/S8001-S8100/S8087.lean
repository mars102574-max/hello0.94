import Direct300.Schedule

namespace Direct300.S8087

def slice : Slice := ⟨27886590853, 27889884381, 94151793179, 94163437128, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205846 := by decide +kernel

def plan : Schedule 27886590853 27889884381 94151793179 94163437128 :=
  .leaf slice bounds.1

end Direct300.S8087
