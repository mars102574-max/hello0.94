import Direct300.Schedule

namespace Direct300.S8146

def slice : Slice := ⟨28080879120, 28084171619, 94838786193, 94850430143, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205782 := by decide +kernel

def plan : Schedule 28080879120 28084171619 94838786193 94850430143 :=
  .leaf slice bounds.1

end Direct300.S8146
