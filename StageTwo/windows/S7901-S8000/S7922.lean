import Direct300.Schedule

namespace Direct300.S7922

def slice : Slice := ⟨27342917152, 27346213602, 92230541526, 92242185477, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206029 := by decide +kernel

def plan : Schedule 27342917152 27346213602 92230541526 92242185477 :=
  .leaf slice bounds.1

end Direct300.S7922
