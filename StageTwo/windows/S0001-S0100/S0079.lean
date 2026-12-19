import Direct300.Schedule

namespace Direct300.S0079

def slice : Slice := ⟨339655298, 343695911, 908472190, 919926465, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 252539 := by decide +kernel

def plan : Schedule 339655298 343695911 908472190 919926465 :=
  .leaf slice bounds.1

end Direct300.S0079
