import Direct300.Schedule

namespace Direct300.S2233

def slice : Slice := ⟨8169496565, 8172983066, 25985847029, 25997492037, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217907 := by decide +kernel

def plan : Schedule 8169496565 8172983066 25985847029 25997492037 :=
  .leaf slice bounds.1

end Direct300.S2233
