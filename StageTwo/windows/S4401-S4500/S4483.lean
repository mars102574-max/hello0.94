import Direct300.Schedule

namespace Direct300.S4483

def slice : Slice := ⟨15878681544, 15882060735, 52186999520, 52198643468, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211200 := by decide +kernel

def plan : Schedule 15878681544 15882060735 52186999520 52198643468 :=
  .leaf slice bounds.1

end Direct300.S4483
