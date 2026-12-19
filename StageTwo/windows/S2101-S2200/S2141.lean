import Direct300.Schedule

namespace Direct300.S2141

def slice : Slice := ⟨7848430519, 7851923693, 24914506160, 24926151170, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218324 := by decide +kernel

def plan : Schedule 7848430519 7851923693 24914506160 24926151170 :=
  .leaf slice bounds.1

end Direct300.S2141
