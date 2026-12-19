import Direct300.Schedule

namespace Direct300.S5002

def slice : Slice := ⟨17628193883, 17631556841, 58230209261, 58241853211, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210185 := by decide +kernel

def plan : Schedule 17628193883 17631556841 58230209261 58241853211 :=
  .leaf slice bounds.1

end Direct300.S5002
