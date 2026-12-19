import Direct300.Schedule

namespace Direct300.S4380

def slice : Slice := ⟨15530445435, 15533828091, 50987672730, 50999316681, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211416 := by decide +kernel

def plan : Schedule 15530445435 15533828091 50987672730 50999316681 :=
  .leaf slice bounds.1

end Direct300.S4380
