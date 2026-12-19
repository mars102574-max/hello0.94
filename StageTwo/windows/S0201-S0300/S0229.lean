import Direct300.Schedule

namespace Direct300.S0229

def slice : Slice := ⟨936807964, 940700372, 2656936227, 2668596496, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 243276 := by decide +kernel

def plan : Schedule 936807964 940700372 2656936227 2668596496 :=
  .leaf slice bounds.1

end Direct300.S0229
