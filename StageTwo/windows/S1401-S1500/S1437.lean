import Direct300.Schedule

namespace Direct300.S1437

def slice : Slice := ⟨5368141498, 5371699168, 16716419524, 16728064534, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222355 := by decide +kernel

def plan : Schedule 5368141498 5371699168 16716419524 16728064534 :=
  .leaf slice bounds.1

end Direct300.S1437
