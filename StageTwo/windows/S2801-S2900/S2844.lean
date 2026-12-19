import Direct300.Schedule

namespace Direct300.S2844

def slice : Slice := ⟨10287689190, 10291137814, 33100947790, 33112592799, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215539 := by decide +kernel

def plan : Schedule 10287689190 10291137814 33100947790 33112592799 :=
  .leaf slice bounds.1

end Direct300.S2844
