import Direct300.Schedule

namespace Direct300.S2991

def slice : Slice := ⟨10794062985, 10797503818, 34812764175, 34824409184, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215053 := by decide +kernel

def plan : Schedule 10794062985 10797503818 34812764175 34824409184 :=
  .leaf slice bounds.1

end Direct300.S2991
