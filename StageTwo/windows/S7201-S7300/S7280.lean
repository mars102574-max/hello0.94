import Direct300.Schedule

namespace Direct300.S7280

def slice : Slice := ⟨25222787679, 25226096159, 84755126008, 84766769958, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206780 := by decide +kernel

def plan : Schedule 25222787679 25226096159 84755126008 84766769958 :=
  .leaf slice bounds.1

end Direct300.S7280
