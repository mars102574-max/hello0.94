import Direct300.Schedule

namespace Direct300.S6956

def slice : Slice := ⟨24149789852, 24153104848, 80982486402, 80994130349, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207188 := by decide +kernel

def plan : Schedule 24149789852 24153104848 80982486402 80994130349 :=
  .leaf slice bounds.1

end Direct300.S6956
