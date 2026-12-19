import Direct300.Schedule

namespace Direct300.S1436

def slice : Slice := ⟨5364583714, 5368141498, 16704774516, 16716419524, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222362 := by decide +kernel

def plan : Schedule 5364583714 5368141498 16704774516 16716419524 :=
  .leaf slice bounds.1

end Direct300.S1436
