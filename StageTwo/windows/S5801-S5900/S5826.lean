import Direct300.Schedule

namespace Direct300.S5826

def slice : Slice := ⟨20389821867, 20393162479, 67824823571, 67836467522, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208789 := by decide +kernel

def plan : Schedule 20389821867 20393162479 67824823571 67836467522 :=
  .leaf slice bounds.1

end Direct300.S5826
