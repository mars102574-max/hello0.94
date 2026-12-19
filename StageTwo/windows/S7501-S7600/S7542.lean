import Direct300.Schedule

namespace Direct300.S7542

def slice : Slice := ⟨26088947086, 26092250523, 87805840752, 87817484702, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206465 := by decide +kernel

def plan : Schedule 26088947086 26092250523 87805840752 87817484702 :=
  .leaf slice bounds.1

end Direct300.S7542
