import Direct300.Schedule

namespace Direct300.S4414

def slice : Slice := ⟨15645436673, 15648818175, 51383567012, 51395210959, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211344 := by decide +kernel

def plan : Schedule 15645436673 15648818175 51383567012 51395210959 :=
  .leaf slice bounds.1

end Direct300.S4414
