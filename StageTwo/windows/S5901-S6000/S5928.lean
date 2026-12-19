import Direct300.Schedule

namespace Direct300.S5928

def slice : Slice := ⟨20730436362, 20733774449, 69012506411, 69024150360, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208631 := by decide +kernel

def plan : Schedule 20730436362 20733774449 69012506411 69024150360 :=
  .leaf slice bounds.1

end Direct300.S5928
