import Direct300.Schedule

namespace Direct300.S2063

def slice : Slice := ⟨7575731233, 7579230313, 24006195425, 24017840435, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218693 := by decide +kernel

def plan : Schedule 7575731233 7579230313 24006195425 24017840435 :=
  .leaf slice bounds.1

end Direct300.S2063
