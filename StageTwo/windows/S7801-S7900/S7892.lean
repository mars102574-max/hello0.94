import Direct300.Schedule

namespace Direct300.S7892

def slice : Slice := ⟨27244015330, 27247312318, 91881223044, 91892866994, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206062 := by decide +kernel

def plan : Schedule 27244015330 27247312318 91881223044 91892866994 :=
  .leaf slice bounds.1

end Direct300.S7892
