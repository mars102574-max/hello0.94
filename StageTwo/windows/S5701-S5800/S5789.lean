import Direct300.Schedule

namespace Direct300.S5789

def slice : Slice := ⟨20266201620, 20269543160, 67393997444, 67405641395, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208847 := by decide +kernel

def plan : Schedule 20266201620 20269543160 67393997444 67405641395 :=
  .leaf slice bounds.1

end Direct300.S5789
