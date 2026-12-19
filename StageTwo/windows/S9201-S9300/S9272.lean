import Direct300.Schedule

namespace Direct300.S9272

def slice : Slice := ⟨31777742467, 31781016742, 107949873226, 107961517172, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 204643 := by decide +kernel

def plan : Schedule 31777742467 31781016742 107949873226 107961517172 :=
  .leaf slice bounds.1

end Direct300.S9272
