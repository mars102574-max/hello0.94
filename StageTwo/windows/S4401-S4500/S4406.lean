import Direct300.Schedule

namespace Direct300.S4406

def slice : Slice := ⟨15618383436, 15621765209, 51290415414, 51302059364, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211361 := by decide +kernel

def plan : Schedule 15618383436 15621765209 51290415414 51302059364 :=
  .leaf slice bounds.1

end Direct300.S4406
