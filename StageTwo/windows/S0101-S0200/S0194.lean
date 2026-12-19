import Direct300.Schedule

namespace Direct300.S0194

def slice : Slice := ⟨800000000, 803925252, 2248826907, 2260487176, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 245329 := by decide +kernel

def plan : Schedule 800000000 803925252 2248826907 2260487176 :=
  .leaf slice bounds.1

end Direct300.S0194
