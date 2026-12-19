import Direct300.Schedule

namespace Direct300.S2487

def slice : Slice := ⟨9052878934, 9056348464, 28943679425, 28955324433, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216846 := by decide +kernel

def plan : Schedule 9052878934 9056348464 28943679425 28955324433 :=
  .leaf slice bounds.1

end Direct300.S2487
