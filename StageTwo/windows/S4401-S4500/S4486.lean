import Direct300.Schedule

namespace Direct300.S4486

def slice : Slice := ⟨15888819019, 15892198111, 52221931369, 52233575320, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211194 := by decide +kernel

def plan : Schedule 15888819019 15892198111 52221931369 52233575320 :=
  .leaf slice bounds.1

end Direct300.S4486
