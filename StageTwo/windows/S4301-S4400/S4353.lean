import Direct300.Schedule

namespace Direct300.S4353

def slice : Slice := ⟨15439095283, 15442479169, 50673267018, 50684912025, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211493 := by decide +kernel

def plan : Schedule 15439095283 15442479169 50673267018 50684912025 :=
  .leaf slice bounds.1

end Direct300.S4353
