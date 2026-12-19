import Direct300.Schedule

namespace Direct300.S7521

def slice : Slice := ⟨26019570550, 26022874384, 87561317816, 87572961766, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206490 := by decide +kernel

def plan : Schedule 26019570550 26022874384 87561317816 87572961766 :=
  .leaf slice bounds.1

end Direct300.S7521
