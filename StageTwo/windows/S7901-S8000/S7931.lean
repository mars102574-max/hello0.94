import Direct300.Schedule

namespace Direct300.S7931

def slice : Slice := ⟨27372584553, 27375880842, 92335337070, 92346981021, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206019 := by decide +kernel

def plan : Schedule 27372584553 27375880842 92335337070 92346981021 :=
  .leaf slice bounds.1

end Direct300.S7931
