import Direct300.Schedule

namespace Direct300.S2620

def slice : Slice := ⟨9513783475, 9517244856, 30492465676, 30504110685, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216337 := by decide +kernel

def plan : Schedule 9513783475 9517244856 30492465676 30504110685 :=
  .leaf slice bounds.1

end Direct300.S2620
