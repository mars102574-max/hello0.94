import Direct300.Schedule

namespace Direct300.S9009

def slice : Slice := ⟨30916078356, 30919356665, 104887514530, 104899158481, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204895 := by decide +kernel

def plan : Schedule 30916078356 30919356665 104887514530 104899158481 :=
  .leaf slice bounds.1

end Direct300.S9009
