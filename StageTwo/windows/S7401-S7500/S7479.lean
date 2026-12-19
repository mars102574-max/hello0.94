import Direct300.Schedule

namespace Direct300.S7479

def slice : Slice := ⟨25880792388, 25884097020, 87072271941, 87083915890, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206540 := by decide +kernel

def plan : Schedule 25880792388 25884097020 87072271941 87083915890 :=
  .leaf slice bounds.1

end Direct300.S7479
