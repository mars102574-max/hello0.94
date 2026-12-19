import Direct300.Schedule

namespace Direct300.S0089

def slice : Slice := ⟨379945680, 383961171, 1023014952, 1034469231, 11454279⟩

theorem bounds : slice.Valid ∧ slice.pages = 250969 := by decide +kernel

def plan : Schedule 379945680 383961171 1023014952 1034469231 :=
  .leaf slice bounds.1

end Direct300.S0089
