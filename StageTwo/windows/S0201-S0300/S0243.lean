import Direct300.Schedule

namespace Direct300.S0243

def slice : Slice := ⟨991225273, 995106064, 2820179955, 2831840224, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 242550 := by decide +kernel

def plan : Schedule 991225273 995106064 2820179955 2831840224 :=
  .leaf slice bounds.1

end Direct300.S0243
