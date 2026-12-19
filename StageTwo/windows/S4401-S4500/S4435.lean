import Direct300.Schedule

namespace Direct300.S4435

def slice : Slice := ⟨15716441143, 15719821938, 51628089949, 51639733897, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211300 := by decide +kernel

def plan : Schedule 15716441143 15719821938 51628089949 51639733897 :=
  .leaf slice bounds.1

end Direct300.S4435
