import Direct300.Schedule

namespace Direct300.S4161

def slice : Slice := ⟨14788743197, 14792133831, 48437425207, 48449070216, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211915 := by decide +kernel

def plan : Schedule 14788743197 14792133831 48437425207 48449070216 :=
  .leaf slice bounds.1

end Direct300.S4161
