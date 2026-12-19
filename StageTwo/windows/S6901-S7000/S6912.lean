import Direct300.Schedule

namespace Direct300.S6912

def slice : Slice := ⟨24003909540, 24007225447, 80470152627, 80481796577, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207245 := by decide +kernel

def plan : Schedule 24003909540 24007225447 80470152627 80481796577 :=
  .leaf slice bounds.1

end Direct300.S6912
