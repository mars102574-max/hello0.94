import Direct300.Schedule

namespace Direct300.S4501

def slice : Slice := ⟨15939501916, 15942880511, 52396590610, 52408234560, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211163 := by decide +kernel

def plan : Schedule 15939501916 15942880511 52396590610 52408234560 :=
  .leaf slice bounds.1

end Direct300.S4501
