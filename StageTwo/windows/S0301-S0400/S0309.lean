import Direct300.Schedule

namespace Direct300.S0309

def slice : Slice := ⟨1245784043, 1249618491, 3589757531, 3601417798, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 239653 := by decide +kernel

def plan : Schedule 1245784043 1249618491 3589757531 3601417798 :=
  .leaf slice bounds.1

end Direct300.S0309
