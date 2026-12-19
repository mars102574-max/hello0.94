import Direct300.Schedule

namespace Direct300.S9132

def slice : Slice := ⟨31319194031, 31322470437, 106319720309, 106331364255, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 204776 := by decide +kernel

def plan : Schedule 31319194031 31322470437 106319720309 106331364255 :=
  .leaf slice bounds.1

end Direct300.S9132
