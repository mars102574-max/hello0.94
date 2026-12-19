import Direct300.Schedule

namespace Direct300.S9216

def slice : Slice := ⟨31594358878, 31597634002, 107297812057, 107309456006, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204696 := by decide +kernel

def plan : Schedule 31594358878 31597634002 107297812057 107309456006 :=
  .leaf slice bounds.1

end Direct300.S9216
