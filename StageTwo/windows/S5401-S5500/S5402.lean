import Direct300.Schedule

namespace Direct300.S5402

def slice : Slice := ⟨18971089224, 18974440872, 62887789023, 62899432973, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209478 := by decide +kernel

def plan : Schedule 18971089224 18974440872 62887789023 62899432973 :=
  .leaf slice bounds.1

end Direct300.S5402
