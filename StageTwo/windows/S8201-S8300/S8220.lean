import Direct300.Schedule

namespace Direct300.S8220

def slice : Slice := ⟨28324477270, 28327768490, 95700438450, 95712082401, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205702 := by decide +kernel

def plan : Schedule 28324477270 28327768490 95700438450 95712082401 :=
  .leaf slice bounds.1

end Direct300.S8220
