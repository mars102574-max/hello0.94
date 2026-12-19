import Direct300.Schedule

namespace Direct300.S1566

def slice : Slice := ⟨5826164094, 5829707661, 18218625740, 18230270749, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221473 := by decide +kernel

def plan : Schedule 5826164094 5829707661 18218625740 18230270749 :=
  .leaf slice bounds.1

end Direct300.S1566
