import Direct300.Schedule

namespace Direct300.S0448

def slice : Slice := ⟨1773227773, 1776983612, 5209232899, 5220864866, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 234740 := by decide +kernel

def plan : Schedule 1773227773 1776983612 5209232899 5220864866 :=
  .leaf slice bounds.1

end Direct300.S0448
