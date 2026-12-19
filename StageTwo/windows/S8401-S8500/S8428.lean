import Direct300.Schedule

namespace Direct300.S8428

def slice : Slice := ⟨29008683947, 29011971637, 98122379925, 98134023876, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205481 := by decide +kernel

def plan : Schedule 29008683947 29011971637 98122379925 98134023876 :=
  .leaf slice bounds.1

end Direct300.S8428
