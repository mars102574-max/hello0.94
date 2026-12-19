import Direct300.Schedule

namespace Direct300.S5888

def slice : Slice := ⟨20596892728, 20600231799, 68546748436, 68558392384, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208692 := by decide +kernel

def plan : Schedule 20596892728 20600231799 68546748436 68558392384 :=
  .leaf slice bounds.1

end Direct300.S5888
