import Direct300.Schedule

namespace Direct300.S2116

def slice : Slice := ⟨7761076956, 7764571997, 24623380926, 24635025937, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218441 := by decide +kernel

def plan : Schedule 7761076956 7764571997 24623380926 24635025937 :=
  .leaf slice bounds.1

end Direct300.S2116
