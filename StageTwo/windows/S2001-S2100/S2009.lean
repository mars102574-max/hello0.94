import Direct300.Schedule

namespace Direct300.S2009

def slice : Slice := ⟨7386665059, 7390168372, 23377364917, 23389009927, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218958 := by decide +kernel

def plan : Schedule 7386665059 7390168372 23377364917 23389009927 :=
  .leaf slice bounds.1

end Direct300.S2009
