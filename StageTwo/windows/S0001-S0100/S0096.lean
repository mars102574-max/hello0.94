import Direct300.Schedule

namespace Direct300.S0096

def slice : Slice := ⟨408356357, 412530961, 1104198231, 1116154180, 11955949⟩

theorem bounds : slice.Valid ∧ slice.pages = 260913 := by decide +kernel

def plan : Schedule 408356357 412530961 1104198231 1116154180 :=
  .leaf slice bounds.1

end Direct300.S0096
