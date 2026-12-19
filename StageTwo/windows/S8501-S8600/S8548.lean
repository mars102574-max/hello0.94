import Direct300.Schedule

namespace Direct300.S8548

def slice : Slice := ⟨29403087768, 29406373464, 99519653854, 99531297804, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205356 := by decide +kernel

def plan : Schedule 29403087768 29406373464 99519653854 99531297804 :=
  .leaf slice bounds.1

end Direct300.S8548
