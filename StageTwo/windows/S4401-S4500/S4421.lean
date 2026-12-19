import Direct300.Schedule

namespace Direct300.S4421

def slice : Slice := ⟨15669106481, 15672487747, 51465074656, 51476718606, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211330 := by decide +kernel

def plan : Schedule 15669106481 15672487747 51465074656 51476718606 :=
  .leaf slice bounds.1

end Direct300.S4421
