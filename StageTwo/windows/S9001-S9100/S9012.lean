import Direct300.Schedule

namespace Direct300.S9012

def slice : Slice := ⟨30925913236, 30929191498, 104922446381, 104934090330, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204892 := by decide +kernel

def plan : Schedule 30925913236 30929191498 104922446381 104934090330 :=
  .leaf slice bounds.1

end Direct300.S9012
