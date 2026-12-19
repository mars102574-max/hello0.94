import Direct300.Schedule

namespace Direct300.S5260

def slice : Slice := ⟨18494877139, 18498232695, 61234348209, 61245992159, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209723 := by decide +kernel

def plan : Schedule 18494877139 18498232695 61234348209 61245992159 :=
  .leaf slice bounds.1

end Direct300.S5260
