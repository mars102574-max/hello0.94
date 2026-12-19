import Direct300.Schedule

namespace Direct300.S5540

def slice : Slice := ⟨19433362576, 19436710532, 64494654043, 64506297993, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209248 := by decide +kernel

def plan : Schedule 19433362576 19436710532 64494654043 64506297993 :=
  .leaf slice bounds.1

end Direct300.S5540
