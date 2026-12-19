import Direct300.Schedule

namespace Direct300.S2319

def slice : Slice := ⟨8469080131, 8472560660, 26987317841, 26998962848, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217534 := by decide +kernel

def plan : Schedule 8469080131 8472560660 26987317841 26998962848 :=
  .leaf slice bounds.1

end Direct300.S2319
