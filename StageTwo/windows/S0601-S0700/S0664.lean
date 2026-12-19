import Direct300.Schedule

namespace Direct300.S0664

def slice : Slice := ⟨2576345043, 2580030201, 7721738335, 7733370303, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 230323 := by decide +kernel

def plan : Schedule 2576345043 2580030201 7721738335 7733370303 :=
  .leaf slice bounds.1

end Direct300.S0664
