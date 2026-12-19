import Direct300.Schedule

namespace Direct300.S5493

def slice : Slice := ⟨19275978788, 19279327990, 63947388418, 63959032368, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209326 := by decide +kernel

def plan : Schedule 19275978788 19279327990 63947388418 63959032368 :=
  .leaf slice bounds.1

end Direct300.S5493
