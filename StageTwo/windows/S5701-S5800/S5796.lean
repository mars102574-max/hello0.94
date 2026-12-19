import Direct300.Schedule

namespace Direct300.S5796

def slice : Slice := ⟨20289591869, 20292933233, 67475505089, 67487149039, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208836 := by decide +kernel

def plan : Schedule 20289591869 20292933233 67475505089 67487149039 :=
  .leaf slice bounds.1

end Direct300.S5796
