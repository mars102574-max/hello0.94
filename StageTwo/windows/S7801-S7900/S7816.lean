import Direct300.Schedule

namespace Direct300.S7816

def slice : Slice := ⟨26993391468, 26996689829, 90996282890, 91007926838, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206148 := by decide +kernel

def plan : Schedule 26993391468 26996689829 90996282890 91007926838 :=
  .leaf slice bounds.1

end Direct300.S7816
