import Direct300.Schedule

namespace Direct300.S9256

def slice : Slice := ⟨31725352001, 31728626518, 107763570035, 107775213982, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204658 := by decide +kernel

def plan : Schedule 31725352001 31728626518 107763570035 107775213982 :=
  .leaf slice bounds.1

end Direct300.S9256
