import Direct300.Schedule

namespace Direct300.S2033

def slice : Slice := ⟨7470722713, 7474224130, 23656845143, 23668490153, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218839 := by decide +kernel

def plan : Schedule 7470722713 7474224130 23656845143 23668490153 :=
  .leaf slice bounds.1

end Direct300.S2033
