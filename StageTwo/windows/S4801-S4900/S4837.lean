import Direct300.Schedule

namespace Direct300.S4837

def slice : Slice := ⟨17072897099, 17076265012, 56308957609, 56320601562, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 210495 := by decide +kernel

def plan : Schedule 17072897099 17076265012 56308957609 56320601562 :=
  .leaf slice bounds.1

end Direct300.S4837
