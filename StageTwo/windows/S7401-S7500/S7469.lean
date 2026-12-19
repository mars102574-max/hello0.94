import Direct300.Schedule

namespace Direct300.S7469

def slice : Slice := ⟨25847745020, 25851049843, 86955832444, 86967476395, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206552 := by decide +kernel

def plan : Schedule 25847745020 25851049843 86955832444 86967476395 :=
  .leaf slice bounds.1

end Direct300.S7469
