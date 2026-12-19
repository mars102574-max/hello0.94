import Direct300.Schedule

namespace Direct300.S0223

def slice : Slice := ⟨913435324, 917332952, 2586974630, 2598634898, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 243602 := by decide +kernel

def plan : Schedule 913435324 917332952 2586974630 2598634898 :=
  .leaf slice bounds.1

end Direct300.S0223
