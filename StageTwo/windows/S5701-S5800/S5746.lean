import Direct300.Schedule

namespace Direct300.S5746

def slice : Slice := ⟨20122491547, 20125834173, 66893307622, 66904951571, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208915 := by decide +kernel

def plan : Schedule 20122491547 20125834173 66893307622 66904951571 :=
  .leaf slice bounds.1

end Direct300.S5746
