import Direct300.Schedule

namespace Direct300.S5745

def slice : Slice := ⟨20119148895, 20122491547, 66881663670, 66893307622, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208916 := by decide +kernel

def plan : Schedule 20119148895 20122491547 66881663670 66893307622 :=
  .leaf slice bounds.1

end Direct300.S5745
