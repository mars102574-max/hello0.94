import Direct300.Schedule

namespace Direct300.S2908

def slice : Slice := ⟨10508292194, 10511737374, 33846228392, 33857873403, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215324 := by decide +kernel

def plan : Schedule 10508292194 10511737374 33846228392 33857873403 :=
  .leaf slice bounds.1

end Direct300.S2908
