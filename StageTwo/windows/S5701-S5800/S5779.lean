import Direct300.Schedule

namespace Direct300.S5779

def slice : Slice := ⟨20232784839, 20236126630, 67277557951, 67289201899, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208862 := by decide +kernel

def plan : Schedule 20232784839 20236126630 67277557951 67289201899 :=
  .leaf slice bounds.1

end Direct300.S5779
