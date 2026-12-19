import Direct300.Schedule

namespace Direct300.S2862

def slice : Slice := ⟨10349756110, 10353203757, 33310557958, 33322202967, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215478 := by decide +kernel

def plan : Schedule 10349756110 10353203757 33310557958 33322202967 :=
  .leaf slice bounds.1

end Direct300.S2862
