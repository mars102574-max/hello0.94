import Direct300.Schedule

namespace Direct300.S7494

def slice : Slice := ⟨25930359866, 25933664212, 87246931181, 87258575129, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206522 := by decide +kernel

def plan : Schedule 25930359866 25933664212 87246931181 87258575129 :=
  .leaf slice bounds.1

end Direct300.S7494
