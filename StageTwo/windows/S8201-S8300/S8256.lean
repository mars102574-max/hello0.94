import Direct300.Schedule

namespace Direct300.S8256

def slice : Slice := ⟨28442950357, 28446240958, 96119620629, 96131264575, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205663 := by decide +kernel

def plan : Schedule 28442950357 28446240958 96119620629 96131264575 :=
  .leaf slice bounds.1

end Direct300.S8256
