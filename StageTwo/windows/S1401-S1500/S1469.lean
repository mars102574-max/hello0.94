import Direct300.Schedule

namespace Direct300.S1469

def slice : Slice := ⟨5481930530, 5485484576, 17089059825, 17100704835, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222128 := by decide +kernel

def plan : Schedule 5481930530 5485484576 17089059825 17100704835 :=
  .leaf slice bounds.1

end Direct300.S1469
