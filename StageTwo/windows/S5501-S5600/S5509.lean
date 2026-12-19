import Direct300.Schedule

namespace Direct300.S5509

def slice : Slice := ⟨19329562827, 19332911604, 64133691609, 64145335560, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209299 := by decide +kernel

def plan : Schedule 19329562827 19332911604 64133691609 64145335560 :=
  .leaf slice bounds.1

end Direct300.S5509
