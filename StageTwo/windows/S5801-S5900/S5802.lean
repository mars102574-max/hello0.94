import Direct300.Schedule

namespace Direct300.S5802

def slice : Slice := ⟨20309639674, 20312980887, 67545368785, 67557012735, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208826 := by decide +kernel

def plan : Schedule 20309639674 20312980887 67545368785 67557012735 :=
  .leaf slice bounds.1

end Direct300.S5802
