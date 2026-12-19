import Direct300.Schedule

namespace Direct300.S1229

def slice : Slice := ⟨4625512703, 4629096307, 14294257564, 14305902572, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223976 := by decide +kernel

def plan : Schedule 4625512703 4629096307 14294257564 14305902572 :=
  .leaf slice bounds.1

end Direct300.S1229
