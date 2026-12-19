import Direct300.Schedule

namespace Direct300.S0459

def slice : Slice := ⟨1814519739, 1818271146, 5337184562, 5348816531, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 234463 := by decide +kernel

def plan : Schedule 1814519739 1818271146 5337184562 5348816531 :=
  .leaf slice bounds.1

end Direct300.S0459
