import Direct300.Schedule

namespace Direct300.S6515

def slice : Slice := ⟨22685819265, 22689143681, 75847504711, 75859148662, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207776 := by decide +kernel

def plan : Schedule 22685819265 22689143681 75847504711 75859148662 :=
  .leaf slice bounds.1

end Direct300.S6515
