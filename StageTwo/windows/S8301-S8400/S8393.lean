import Direct300.Schedule

namespace Direct300.S8393

def slice : Slice := ⟨28893604244, 28896892521, 97714841695, 97726485645, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205518 := by decide +kernel

def plan : Schedule 28893604244 28896892521 97714841695 97726485645 :=
  .leaf slice bounds.1

end Direct300.S8393
