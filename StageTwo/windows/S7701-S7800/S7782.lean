import Direct300.Schedule

namespace Direct300.S7782

def slice : Slice := ⟨26881236354, 26884535334, 90600388611, 90612032559, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206187 := by decide +kernel

def plan : Schedule 26881236354 26884535334 90600388611 90612032559 :=
  .leaf slice bounds.1

end Direct300.S7782
