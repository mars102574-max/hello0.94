import Direct300.Schedule

namespace Direct300.S8537

def slice : Slice := ⟨29366944025, 29370229903, 99391570411, 99403214362, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205368 := by decide +kernel

def plan : Schedule 29366944025 29370229903 99391570411 99403214362 :=
  .leaf slice bounds.1

end Direct300.S8537
