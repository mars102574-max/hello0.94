import Direct300.Schedule

namespace Direct300.S2064

def slice : Slice := ⟨7579230313, 7582729316, 24017840435, 24029485446, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218688 := by decide +kernel

def plan : Schedule 7579230313 7582729316 24017840435 24029485446 :=
  .leaf slice bounds.1

end Direct300.S2064
