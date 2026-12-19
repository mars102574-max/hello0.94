import Direct300.Schedule

namespace Direct300.S2796

def slice : Slice := ⟨10122090757, 10125542021, 32541987337, 32553632348, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215704 := by decide +kernel

def plan : Schedule 10122090757 10125542021 32541987337 32553632348 :=
  .leaf slice bounds.1

end Direct300.S2796
