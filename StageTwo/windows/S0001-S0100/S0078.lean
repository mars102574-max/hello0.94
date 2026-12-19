import Direct300.Schedule

namespace Direct300.S0078

def slice : Slice := ⟨335611983, 339655298, 897017913, 908472190, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 252708 := by decide +kernel

def plan : Schedule 335611983 339655298 897017913 908472190 :=
  .leaf slice bounds.1

end Direct300.S0078
