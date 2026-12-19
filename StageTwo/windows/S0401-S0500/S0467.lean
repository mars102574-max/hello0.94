import Direct300.Schedule

namespace Direct300.S0467

def slice : Slice := ⟨1844519926, 1848268181, 5430240321, 5441872289, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 234266 := by decide +kernel

def plan : Schedule 1844519926 1848268181 5430240321 5441872289 :=
  .leaf slice bounds.1

end Direct300.S0467
