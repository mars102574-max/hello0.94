import Direct300.Schedule

namespace Direct300.S8732

def slice : Slice := ⟨30007380327, 30010663024, 101662140546, 101673784496, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205169 := by decide +kernel

def plan : Schedule 30007380327 30010663024 101662140546 101673784496 :=
  .leaf slice bounds.1

end Direct300.S8732
