import Direct300.Schedule

namespace Direct300.S5492

def slice : Slice := ⟨19272629560, 19275978788, 63935744472, 63947388418, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209327 := by decide +kernel

def plan : Schedule 19272629560 19275978788 63935744472 63947388418 :=
  .leaf slice bounds.1

end Direct300.S5492
