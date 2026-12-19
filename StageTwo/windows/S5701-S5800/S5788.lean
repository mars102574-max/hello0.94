import Direct300.Schedule

namespace Direct300.S5788

def slice : Slice := ⟨20262860055, 20266201620, 67382353493, 67393997444, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208848 := by decide +kernel

def plan : Schedule 20262860055 20266201620 67382353493 67393997444 :=
  .leaf slice bounds.1

end Direct300.S5788
