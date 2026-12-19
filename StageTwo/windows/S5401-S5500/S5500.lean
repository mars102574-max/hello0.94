import Direct300.Schedule

namespace Direct300.S5500

def slice : Slice := ⟨19299422643, 19302771659, 64028896065, 64040540016, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209314 := by decide +kernel

def plan : Schedule 19299422643 19302771659 64028896065 64040540016 :=
  .leaf slice bounds.1

end Direct300.S5500
