import Direct300.Schedule

namespace Direct300.S4252

def slice : Slice := ⟨15097144570, 15100531965, 49497121064, 49508766074, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211713 := by decide +kernel

def plan : Schedule 15097144570 15100531965 49497121064 49508766074 :=
  .leaf slice bounds.1

end Direct300.S4252
