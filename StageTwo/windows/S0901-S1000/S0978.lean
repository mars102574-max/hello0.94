import Direct300.Schedule

namespace Direct300.S0978

def slice : Slice := ⟨3722245721, 3725863794, 11374176795, 11385808763, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 226130 := by decide +kernel

def plan : Schedule 3722245721 3725863794 11374176795 11385808763 :=
  .leaf slice bounds.1

end Direct300.S0978
