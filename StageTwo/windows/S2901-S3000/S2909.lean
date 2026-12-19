import Direct300.Schedule

namespace Direct300.S2909

def slice : Slice := ⟨10511737374, 10515182500, 33857873403, 33869518411, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215321 := by decide +kernel

def plan : Schedule 10511737374 10515182500 33857873403 33869518411 :=
  .leaf slice bounds.1

end Direct300.S2909
