import Direct300.Schedule

namespace Direct300.S6154

def slice : Slice := ⟨21484228923, 21487561580, 71644038976, 71655682927, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208292 := by decide +kernel

def plan : Schedule 21484228923 21487561580 71644038976 71655682927 :=
  .leaf slice bounds.1

end Direct300.S6154
