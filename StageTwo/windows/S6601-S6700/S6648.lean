import Direct300.Schedule

namespace Direct300.S6648

def slice : Slice := ⟨23127773689, 23131095193, 77396149983, 77407793933, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207594 := by decide +kernel

def plan : Schedule 23127773689 23131095193 77396149983 77407793933 :=
  .leaf slice bounds.1

end Direct300.S6648
