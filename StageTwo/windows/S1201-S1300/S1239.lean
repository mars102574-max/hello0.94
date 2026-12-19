import Direct300.Schedule

namespace Direct300.S1239

def slice : Slice := ⟨4661342647, 4664924898, 14410707658, 14422352667, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223891 := by decide +kernel

def plan : Schedule 4661342647 4664924898 14410707658 14422352667 :=
  .leaf slice bounds.1

end Direct300.S1239
