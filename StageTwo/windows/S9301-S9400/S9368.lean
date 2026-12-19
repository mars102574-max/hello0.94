import Direct300.Schedule

namespace Direct300.S9368

def slice : Slice := ⟨32092004340, 32095277175, 109067692366, 109079336317, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204553 := by decide +kernel

def plan : Schedule 32092004340 32095277175 109067692366 109079336317 :=
  .leaf slice bounds.1

end Direct300.S9368
