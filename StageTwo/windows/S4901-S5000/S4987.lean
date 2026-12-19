import Direct300.Schedule

namespace Direct300.S4987

def slice : Slice := ⟨17577745974, 17581109375, 58055550020, 58067193970, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210213 := by decide +kernel

def plan : Schedule 17577745974 17581109375 58055550020 58067193970 :=
  .leaf slice bounds.1

end Direct300.S4987
