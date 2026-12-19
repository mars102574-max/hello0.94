import Direct300.Schedule

namespace Direct300.S4277

def slice : Slice := ⟨15181818910, 15185205428, 49788246301, 49799891310, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211658 := by decide +kernel

def plan : Schedule 15181818910 15185205428 49788246301 49799891310 :=
  .leaf slice bounds.1

end Direct300.S4277
