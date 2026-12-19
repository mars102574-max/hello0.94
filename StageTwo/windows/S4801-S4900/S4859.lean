import Direct300.Schedule

namespace Direct300.S4859

def slice : Slice := ⟨17146984118, 17150351360, 56565124496, 56576768447, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210453 := by decide +kernel

def plan : Schedule 17146984118 17150351360 56565124496 56576768447 :=
  .leaf slice bounds.1

end Direct300.S4859
