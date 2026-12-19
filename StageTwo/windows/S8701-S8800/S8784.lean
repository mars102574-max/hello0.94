import Direct300.Schedule

namespace Direct300.S8784

def slice : Slice := ⟨30178059240, 30181341102, 102267625913, 102279269864, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205117 := by decide +kernel

def plan : Schedule 30178059240 30181341102 102267625913 102279269864 :=
  .leaf slice bounds.1

end Direct300.S8784
