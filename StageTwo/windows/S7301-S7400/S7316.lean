import Direct300.Schedule

namespace Direct300.S7316

def slice : Slice := ⟨25341880625, 25345188401, 85174308187, 85185952138, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206736 := by decide +kernel

def plan : Schedule 25341880625 25345188401 85174308187 85185952138 :=
  .leaf slice bounds.1

end Direct300.S7316
