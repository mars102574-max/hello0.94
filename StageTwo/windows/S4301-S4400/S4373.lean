import Direct300.Schedule

namespace Direct300.S4373

def slice : Slice := ⟨15506765891, 15510148786, 50906165084, 50917809036, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211431 := by decide +kernel

def plan : Schedule 15506765891 15510148786 50906165084 50917809036 :=
  .leaf slice bounds.1

end Direct300.S4373
