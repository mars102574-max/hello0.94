import Direct300.Schedule

namespace Direct300.S5552

def slice : Slice := ⟨19473536305, 19476883945, 64634381434, 64646025385, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209228 := by decide +kernel

def plan : Schedule 19473536305 19476883945 64634381434 64646025385 :=
  .leaf slice bounds.1

end Direct300.S5552
