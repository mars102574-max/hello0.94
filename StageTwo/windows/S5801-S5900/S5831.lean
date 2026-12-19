import Direct300.Schedule

namespace Direct300.S5831

def slice : Slice := ⟨20406524677, 20409865164, 67883043320, 67894687270, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208781 := by decide +kernel

def plan : Schedule 20406524677 20409865164 67883043320 67894687270 :=
  .leaf slice bounds.1

end Direct300.S5831
