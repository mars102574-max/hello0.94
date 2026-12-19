import Direct300.Schedule

namespace Direct300.S9398

def slice : Slice := ⟨32190182884, 32193455271, 109417010851, 109428654799, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204525 := by decide +kernel

def plan : Schedule 32190182884 32193455271 109417010851 109428654799 :=
  .leaf slice bounds.1

end Direct300.S9398
