import Direct300.Schedule

namespace Direct300.S7486

def slice : Slice := ⟨25903924411, 25907228909, 87153779586, 87165423533, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206532 := by decide +kernel

def plan : Schedule 25903924411 25907228909 87153779586 87165423533 :=
  .leaf slice bounds.1

end Direct300.S7486
