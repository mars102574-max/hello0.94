import Direct300.Schedule

namespace Direct300.S7480

def slice : Slice := ⟨25884097020, 25887401632, 87083915890, 87095559837, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206539 := by decide +kernel

def plan : Schedule 25884097020 25887401632 87083915890 87095559837 :=
  .leaf slice bounds.1

end Direct300.S7480
