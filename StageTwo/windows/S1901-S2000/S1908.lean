import Direct300.Schedule

namespace Direct300.S1908

def slice : Slice := ⟨7032413026, 7035924600, 22201218965, 22212863973, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219474 := by decide +kernel

def plan : Schedule 7032413026 7035924600 22201218965 22212863973 :=
  .leaf slice bounds.1

end Direct300.S1908
