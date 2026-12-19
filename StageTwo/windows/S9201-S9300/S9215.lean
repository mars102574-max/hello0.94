import Direct300.Schedule

namespace Direct300.S9215

def slice : Slice := ⟨31591083739, 31594358878, 107286168107, 107297812057, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204697 := by decide +kernel

def plan : Schedule 31591083739 31594358878 107286168107 107297812057 :=
  .leaf slice bounds.1

end Direct300.S9215
