import Direct300.Schedule

namespace Direct300.S6176

def slice : Slice := ⟨21557541932, 21560874072, 71900205863, 71911849814, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208259 := by decide +kernel

def plan : Schedule 21557541932 21560874072 71900205863 71911849814 :=
  .leaf slice bounds.1

end Direct300.S6176
