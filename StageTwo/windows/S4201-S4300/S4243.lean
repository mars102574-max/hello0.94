import Direct300.Schedule

namespace Direct300.S4243

def slice : Slice := ⟨15066656432, 15070044144, 49392315981, 49403960991, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211732 := by decide +kernel

def plan : Schedule 15066656432 15070044144 49392315981 49403960991 :=
  .leaf slice bounds.1

end Direct300.S4243
