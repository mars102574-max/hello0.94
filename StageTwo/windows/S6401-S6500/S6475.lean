import Direct300.Schedule

namespace Direct300.S6475

def slice : Slice := ⟨22552824439, 22556149743, 75381746737, 75393390685, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207832 := by decide +kernel

def plan : Schedule 22552824439 22556149743 75381746737 75393390685 :=
  .leaf slice bounds.1

end Direct300.S6475
