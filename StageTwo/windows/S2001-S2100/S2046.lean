import Direct300.Schedule

namespace Direct300.S2046

def slice : Slice := ⟨7516235017, 7519735417, 23808230265, 23819875276, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218775 := by decide +kernel

def plan : Schedule 7516235017 7519735417 23808230265 23819875276 :=
  .leaf slice bounds.1

end Direct300.S2046
