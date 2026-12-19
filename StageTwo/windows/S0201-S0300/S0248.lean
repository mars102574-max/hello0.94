import Direct300.Schedule

namespace Direct300.S0248

def slice : Slice := ⟨1010621245, 1014498064, 2878481285, 2890141554, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 242302 := by decide +kernel

def plan : Schedule 1010621245 1014498064 2878481285 2890141554 :=
  .leaf slice bounds.1

end Direct300.S0248
