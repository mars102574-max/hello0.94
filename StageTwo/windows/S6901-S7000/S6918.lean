import Direct300.Schedule

namespace Direct300.S6918

def slice : Slice := ⟨24023804670, 24027120453, 80540016323, 80551660274, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207237 := by decide +kernel

def plan : Schedule 24023804670 24027120453 80540016323 80551660274 :=
  .leaf slice bounds.1

end Direct300.S6918
