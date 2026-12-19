import Direct300.Schedule

namespace Direct300.S6634

def slice : Slice := ⟨23081270357, 23084592164, 77233134693, 77244778640, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207613 := by decide +kernel

def plan : Schedule 23081270357 23084592164 77233134693 77244778640 :=
  .leaf slice bounds.1

end Direct300.S6634
