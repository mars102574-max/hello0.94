import Direct300.Schedule

namespace Direct300.S4667

def slice : Slice := ⟨16499901723, 16503274936, 54329486210, 54341130160, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210826 := by decide +kernel

def plan : Schedule 16499901723 16503274936 54329486210 54341130160 :=
  .leaf slice bounds.1

end Direct300.S4667
