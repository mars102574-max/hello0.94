import Direct300.Schedule

namespace Direct300.S1953

def slice : Slice := ⟨7190351271, 7193859107, 22725244387, 22736889397, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219240 := by decide +kernel

def plan : Schedule 7190351271 7193859107 22725244387 22736889397 :=
  .leaf slice bounds.1

end Direct300.S1953
