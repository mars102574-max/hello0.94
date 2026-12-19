import Direct300.Schedule

namespace Direct300.S9219

def slice : Slice := ⟨31604184205, 31607459283, 107332743908, 107344387854, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 204693 := by decide +kernel

def plan : Schedule 31604184205 31607459283 107332743908 107344387854 :=
  .leaf slice bounds.1

end Direct300.S9219
