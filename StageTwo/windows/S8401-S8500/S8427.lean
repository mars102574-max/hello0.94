import Direct300.Schedule

namespace Direct300.S8427

def slice : Slice := ⟨29005396241, 29008683947, 98110735978, 98122379925, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205482 := by decide +kernel

def plan : Schedule 29005396241 29008683947 98110735978 98122379925 :=
  .leaf slice bounds.1

end Direct300.S8427
