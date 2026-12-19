import Direct300.Schedule

namespace Direct300.S4961

def slice : Slice := ⟨17490287149, 17493651321, 57752807336, 57764451285, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210261 := by decide +kernel

def plan : Schedule 17490287149 17493651321 57752807336 57764451285 :=
  .leaf slice bounds.1

end Direct300.S4961
