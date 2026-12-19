import Direct300.Schedule

namespace Direct300.S1143

def slice : Slice := ⟨4317006044, 4320597773, 13293451783, 13305083752, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224484 := by decide +kernel

def plan : Schedule 4317006044 4320597773 13293451783 13305083752 :=
  .leaf slice bounds.1

end Direct300.S1143
