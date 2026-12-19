import Direct300.Schedule

namespace Direct300.S6822

def slice : Slice := ⟨23705392499, 23708710288, 79422197179, 79433841130, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207362 := by decide +kernel

def plan : Schedule 23705392499 23708710288 79422197179 79433841130 :=
  .leaf slice bounds.1

end Direct300.S6822
