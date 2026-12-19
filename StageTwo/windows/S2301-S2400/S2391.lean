import Direct300.Schedule

namespace Direct300.S2391

def slice : Slice := ⟨8719506305, 8722982018, 27825758517, 27837403527, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217233 := by decide +kernel

def plan : Schedule 8719506305 8722982018 27825758517 27837403527 :=
  .leaf slice bounds.1

end Direct300.S2391
