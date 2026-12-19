import Direct300.Schedule

namespace Direct300.S1901

def slice : Slice := ⟨7007829647, 7011341811, 22119703899, 22131348907, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219511 := by decide +kernel

def plan : Schedule 7007829647 7011341811 22119703899 22131348907 :=
  .leaf slice bounds.1

end Direct300.S1901
