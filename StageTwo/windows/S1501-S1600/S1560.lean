import Direct300.Schedule

namespace Direct300.S1560

def slice : Slice := ⟨5804900498, 5808444692, 18148755684, 18160400692, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221513 := by decide +kernel

def plan : Schedule 5804900498 5808444692 18148755684 18160400692 :=
  .leaf slice bounds.1

end Direct300.S1560
