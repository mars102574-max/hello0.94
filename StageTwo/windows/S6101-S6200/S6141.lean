import Direct300.Schedule

namespace Direct300.S6141

def slice : Slice := ⟨21440902245, 21444235208, 71492667635, 71504311585, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208311 := by decide +kernel

def plan : Schedule 21440902245 21444235208 71492667635 71504311585 :=
  .leaf slice bounds.1

end Direct300.S6141
