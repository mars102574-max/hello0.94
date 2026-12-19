import Direct300.Schedule

namespace Direct300.S4973

def slice : Slice := ⟨17530655253, 17534019069, 57892534729, 57904178679, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210239 := by decide +kernel

def plan : Schedule 17530655253 17534019069 57892534729 57904178679 :=
  .leaf slice bounds.1

end Direct300.S4973
