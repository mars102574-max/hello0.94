import Direct300.Schedule

namespace Direct300.S5721

def slice : Slice := ⟨20038917639, 20042260900, 66602208885, 66613852833, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208954 := by decide +kernel

def plan : Schedule 20038917639 20042260900 66602208885 66613852833 :=
  .leaf slice bounds.1

end Direct300.S5721
