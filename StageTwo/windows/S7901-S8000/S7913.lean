import Direct300.Schedule

namespace Direct300.S7913

def slice : Slice := ⟨27313248301, 27316544912, 92125745982, 92137389933, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206039 := by decide +kernel

def plan : Schedule 27313248301 27316544912 92125745982 92137389933 :=
  .leaf slice bounds.1

end Direct300.S7913
