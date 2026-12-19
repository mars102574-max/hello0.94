import Direct300.Schedule

namespace Direct300.S6545

def slice : Slice := ⟨22785542128, 22788865882, 76196823193, 76208467144, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207735 := by decide +kernel

def plan : Schedule 22785542128 22788865882 76196823193 76208467144 :=
  .leaf slice bounds.1

end Direct300.S6545
