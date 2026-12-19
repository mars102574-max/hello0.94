import Direct300.Schedule

namespace Direct300.S1955

def slice : Slice := ⟨7197366862, 7200874534, 22748534409, 22760179418, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219230 := by decide +kernel

def plan : Schedule 7197366862 7200874534 22748534409 22760179418 :=
  .leaf slice bounds.1

end Direct300.S1955
