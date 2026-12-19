import Direct300.Schedule

namespace Direct300.S5801

def slice : Slice := ⟨20306298436, 20309639674, 67533724836, 67545368785, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208828 := by decide +kernel

def plan : Schedule 20306298436 20309639674 67533724836 67545368785 :=
  .leaf slice bounds.1

end Direct300.S5801
