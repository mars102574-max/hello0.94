import Direct300.Schedule

namespace Direct300.S1318

def slice : Slice := ⟨4943934637, 4947506599, 15330663402, 15342308412, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223248 := by decide +kernel

def plan : Schedule 4943934637 4947506599 15330663402 15342308412 :=
  .leaf slice bounds.1

end Direct300.S1318
