import Direct300.Schedule

namespace Direct300.S0601

def slice : Slice := ⟨2343624955, 2347327776, 6988924248, 7000556219, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 231427 := by decide +kernel

def plan : Schedule 2343624955 2347327776 6988924248 7000556219 :=
  .leaf slice bounds.1

end Direct300.S0601
