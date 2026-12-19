import Direct300.Schedule

namespace Direct300.S4962

def slice : Slice := ⟨17493651321, 17497015464, 57764451285, 57776095237, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210259 := by decide +kernel

def plan : Schedule 17493651321 17497015464 57764451285 57776095237 :=
  .leaf slice bounds.1

end Direct300.S4962
