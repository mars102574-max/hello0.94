import Direct300.Schedule

namespace Direct300.S2640

def slice : Slice := ⟨9582999808, 9586460003, 30725365867, 30737010877, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216263 := by decide +kernel

def plan : Schedule 9582999808 9586460003 30725365867 30737010877 :=
  .leaf slice bounds.1

end Direct300.S2640
