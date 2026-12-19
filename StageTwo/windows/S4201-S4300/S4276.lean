import Direct300.Schedule

namespace Direct300.S4276

def slice : Slice := ⟨15178432357, 15181818910, 49776601291, 49788246301, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211660 := by decide +kernel

def plan : Schedule 15178432357 15181818910 49776601291 49788246301 :=
  .leaf slice bounds.1

end Direct300.S4276
