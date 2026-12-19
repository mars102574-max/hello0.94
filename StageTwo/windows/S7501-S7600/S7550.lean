import Direct300.Schedule

namespace Direct300.S7550

def slice : Slice := ⟨26115374051, 26118677337, 87898992348, 87910636299, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206456 := by decide +kernel

def plan : Schedule 26115374051 26118677337 87898992348 87910636299 :=
  .leaf slice bounds.1

end Direct300.S7550
