import Direct300.Schedule

namespace Direct300.S2222

def slice : Slice := ⟨8131140362, 8134627645, 25857751926, 25869396934, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217956 := by decide +kernel

def plan : Schedule 8131140362 8134627645 25857751926 25869396934 :=
  .leaf slice bounds.1

end Direct300.S2222
