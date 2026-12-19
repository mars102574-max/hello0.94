import Direct300.Schedule

namespace Direct300.S1839

def slice : Slice := ⟨6789908477, 6793425974, 21397713313, 21409358323, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219844 := by decide +kernel

def plan : Schedule 6789908477 6793425974 21397713313 21409358323 :=
  .leaf slice bounds.1

end Direct300.S1839
