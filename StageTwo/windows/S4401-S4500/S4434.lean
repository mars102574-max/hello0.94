import Direct300.Schedule

namespace Direct300.S4434

def slice : Slice := ⟨15713060315, 15716441143, 51616446000, 51628089949, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211302 := by decide +kernel

def plan : Schedule 15713060315 15716441143 51616446000 51628089949 :=
  .leaf slice bounds.1

end Direct300.S4434
