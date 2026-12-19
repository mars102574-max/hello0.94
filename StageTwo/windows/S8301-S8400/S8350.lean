import Direct300.Schedule

namespace Direct300.S8350

def slice : Slice := ⟨28752192393, 28755481395, 97214151872, 97225795822, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205563 := by decide +kernel

def plan : Schedule 28752192393 28755481395 97214151872 97225795822 :=
  .leaf slice bounds.1

end Direct300.S8350
