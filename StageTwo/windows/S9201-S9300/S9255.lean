import Direct300.Schedule

namespace Direct300.S9255

def slice : Slice := ⟨31722077468, 31725352001, 107751926083, 107763570035, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204659 := by decide +kernel

def plan : Schedule 31722077468 31725352001 107751926083 107763570035 :=
  .leaf slice bounds.1

end Direct300.S9255
