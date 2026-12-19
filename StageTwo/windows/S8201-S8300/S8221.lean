import Direct300.Schedule

namespace Direct300.S8221

def slice : Slice := ⟨28327768490, 28331059692, 95712082401, 95723726348, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205701 := by decide +kernel

def plan : Schedule 28327768490 28331059692 95712082401 95723726348 :=
  .leaf slice bounds.1

end Direct300.S8221
