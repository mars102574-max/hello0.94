import Direct300.Schedule

namespace Direct300.S9292

def slice : Slice := ⟨31843225114, 31846499088, 108182752214, 108194396163, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204624 := by decide +kernel

def plan : Schedule 31843225114 31846499088 108182752214 108194396163 :=
  .leaf slice bounds.1

end Direct300.S9292
