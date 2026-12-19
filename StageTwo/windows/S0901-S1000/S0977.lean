import Direct300.Schedule

namespace Direct300.S0977

def slice : Slice := ⟨3718627473, 3722245721, 11362544826, 11374176795, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226141 := by decide +kernel

def plan : Schedule 3718627473 3722245721 11362544826 11374176795 :=
  .leaf slice bounds.1

end Direct300.S0977
