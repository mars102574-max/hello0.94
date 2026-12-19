import Direct300.Schedule

namespace Direct300.S0665

def slice : Slice := ⟨2580030201, 2583715095, 7733370303, 7745002274, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 230306 := by decide +kernel

def plan : Schedule 2580030201 2583715095 7733370303 7745002274 :=
  .leaf slice bounds.1

end Direct300.S0665
