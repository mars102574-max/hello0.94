import Direct300.Schedule

namespace Direct300.S6438

def slice : Slice := ⟨22429772484, 22433098615, 74950920608, 74962564557, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207884 := by decide +kernel

def plan : Schedule 22429772484 22433098615 74950920608 74962564557 :=
  .leaf slice bounds.1

end Direct300.S6438
