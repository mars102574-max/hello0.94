import Direct300.Schedule

namespace Direct300.S2120

def slice : Slice := ⟨7775056668, 7778551409, 24669960962, 24681605975, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 218422 := by decide +kernel

def plan : Schedule 7775056668 7778551409 24669960962 24681605975 :=
  .leaf slice bounds.1

end Direct300.S2120
