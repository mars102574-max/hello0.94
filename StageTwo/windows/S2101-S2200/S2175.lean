import Direct300.Schedule

namespace Direct300.S2175

def slice : Slice := ⟨7967157025, 7970647697, 25310436481, 25322081490, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218167 := by decide +kernel

def plan : Schedule 7967157025 7970647697 25310436481 25322081490 :=
  .leaf slice bounds.1

end Direct300.S2175
