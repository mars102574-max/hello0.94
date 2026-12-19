import Direct300.Schedule

namespace Direct300.S2034

def slice : Slice := ⟨7474224130, 7477725468, 23668490153, 23680135163, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218834 := by decide +kernel

def plan : Schedule 7474224130 7477725468 23668490153 23680135163 :=
  .leaf slice bounds.1

end Direct300.S2034
