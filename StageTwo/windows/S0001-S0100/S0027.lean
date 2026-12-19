import Direct300.Schedule

namespace Direct300.S0027

def slice : Slice := ⟨121694542, 126069429, 305615075, 317310510, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 273431 := by decide +kernel

def plan : Schedule 121694542 126069429 305615075 317310510 :=
  .leaf slice bounds.1

end Direct300.S0027
