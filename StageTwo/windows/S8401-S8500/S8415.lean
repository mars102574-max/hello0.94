import Direct300.Schedule

namespace Direct300.S8415

def slice : Slice := ⟨28965942457, 28969230364, 97971008584, 97982652531, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205495 := by decide +kernel

def plan : Schedule 28965942457 28969230364 97971008584 97982652531 :=
  .leaf slice bounds.1

end Direct300.S8415
