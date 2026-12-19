import Direct300.Schedule

namespace Direct300.S0568

def slice : Slice := ⟨2221262246, 2224975146, 6605069250, 6616701221, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 232057 := by decide +kernel

def plan : Schedule 2221262246 2224975146 6605069250 6616701221 :=
  .leaf slice bounds.1

end Direct300.S0568
