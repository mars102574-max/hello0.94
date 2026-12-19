import Direct300.Schedule

namespace Direct300.S8779

def slice : Slice := ⟨30161649692, 30164931634, 102209406168, 102221050118, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205122 := by decide +kernel

def plan : Schedule 30161649692 30164931634 102209406168 102221050118 :=
  .leaf slice bounds.1

end Direct300.S8779
