import Direct300.Schedule

namespace Direct300.S6953

def slice : Slice := ⟨24139844738, 24143159797, 80947554553, 80959198503, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207192 := by decide +kernel

def plan : Schedule 24139844738 24143159797 80947554553 80959198503 :=
  .leaf slice bounds.1

end Direct300.S6953
