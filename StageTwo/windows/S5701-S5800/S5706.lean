import Direct300.Schedule

namespace Direct300.S5706

def slice : Slice := ⟨19988765652, 19992109296, 66427549644, 66439193591, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208978 := by decide +kernel

def plan : Schedule 19988765652 19992109296 66427549644 66439193591 :=
  .leaf slice bounds.1

end Direct300.S5706
