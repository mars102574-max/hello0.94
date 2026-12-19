import Direct300.Schedule

namespace Direct300.S1840

def slice : Slice := ⟨6793425974, 6796943383, 21409358323, 21421003331, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219839 := by decide +kernel

def plan : Schedule 6793425974 6796943383 21409358323 21421003331 :=
  .leaf slice bounds.1

end Direct300.S1840
