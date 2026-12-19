import Direct300.Schedule

namespace Direct300.S4379

def slice : Slice := ⟨15527062746, 15530445435, 50976028783, 50987672730, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211419 := by decide +kernel

def plan : Schedule 15527062746 15530445435 50976028783 50987672730 :=
  .leaf slice bounds.1

end Direct300.S4379
