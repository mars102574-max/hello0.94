import Direct300.Schedule

namespace Direct300.S5145

def slice : Slice := ⟨18108800504, 18112159309, 59895294027, 59906937975, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209926 := by decide +kernel

def plan : Schedule 18108800504 18112159309 59895294027 59906937975 :=
  .leaf slice bounds.1

end Direct300.S5145
