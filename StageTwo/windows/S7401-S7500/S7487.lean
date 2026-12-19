import Direct300.Schedule

namespace Direct300.S7487

def slice : Slice := ⟨25907228909, 25910533389, 87165423533, 87177067486, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206530 := by decide +kernel

def plan : Schedule 25907228909 25910533389 87165423533 87177067486 :=
  .leaf slice bounds.1

end Direct300.S7487
