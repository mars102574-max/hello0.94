import Direct300.Schedule

namespace Direct300.S6476

def slice : Slice := ⟨22556149743, 22559475025, 75393390685, 75405034635, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207831 := by decide +kernel

def plan : Schedule 22556149743 22559475025 75393390685 75405034635 :=
  .leaf slice bounds.1

end Direct300.S6476
