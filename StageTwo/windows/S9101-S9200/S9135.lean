import Direct300.Schedule

namespace Direct300.S9135

def slice : Slice := ⟨31329023205, 31332299566, 106354652155, 106366296105, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204773 := by decide +kernel

def plan : Schedule 31329023205 31332299566 106354652155 106366296105 :=
  .leaf slice bounds.1

end Direct300.S9135
