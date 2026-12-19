import Direct300.Schedule

namespace Direct300.S7335

def slice : Slice := ⟨25404725027, 25408032433, 85395543225, 85407187176, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206713 := by decide +kernel

def plan : Schedule 25404725027 25408032433 85395543225 85407187176 :=
  .leaf slice bounds.1

end Direct300.S7335
