import Direct300.Schedule

namespace Direct300.S9153

def slice : Slice := ⟨31387995354, 31391271439, 106564243243, 106575887193, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204756 := by decide +kernel

def plan : Schedule 31387995354 31391271439 106564243243 106575887193 :=
  .leaf slice bounds.1

end Direct300.S9153
