import Direct300.Schedule

namespace Direct300.S9070

def slice : Slice := ⟨31116026753, 31119304115, 105597795446, 105609439396, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204836 := by decide +kernel

def plan : Schedule 31116026753 31119304115 105597795446 105609439396 :=
  .leaf slice bounds.1

end Direct300.S9070
