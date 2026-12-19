import Direct300.Schedule

namespace Direct300.S2106

def slice : Slice := ⟨7726122407, 7729618201, 24506930832, 24518575841, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218488 := by decide +kernel

def plan : Schedule 7726122407 7729618201 24506930832 24518575841 :=
  .leaf slice bounds.1

end Direct300.S2106
