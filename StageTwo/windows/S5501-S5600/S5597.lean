import Direct300.Schedule

namespace Direct300.S5597

def slice : Slice := ⟨19624154091, 19627500551, 65158359158, 65170003107, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209154 := by decide +kernel

def plan : Schedule 19624154091 19627500551 65158359158 65170003107 :=
  .leaf slice bounds.1

end Direct300.S5597
