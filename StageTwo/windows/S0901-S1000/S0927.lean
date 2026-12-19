import Direct300.Schedule

namespace Direct300.S0927

def slice : Slice := ⟨3537488670, 3541115880, 10780946346, 10792578313, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 226701 := by decide +kernel

def plan : Schedule 3537488670 3541115880 10780946346 10792578313 :=
  .leaf slice bounds.1

end Direct300.S0927
