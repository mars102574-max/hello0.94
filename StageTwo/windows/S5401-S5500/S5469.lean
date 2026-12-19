import Direct300.Schedule

namespace Direct300.S5469

def slice : Slice := ⟨19195589936, 19198939779, 63667933635, 63679577583, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209366 := by decide +kernel

def plan : Schedule 19195589936 19198939779 63667933635 63679577583 :=
  .leaf slice bounds.1

end Direct300.S5469
