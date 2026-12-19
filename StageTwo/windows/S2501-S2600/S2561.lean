import Direct300.Schedule

namespace Direct300.S2561

def slice : Slice := ⟨9309455687, 9312920626, 29805410120, 29817055129, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216559 := by decide +kernel

def plan : Schedule 9309455687 9312920626 29805410120 29817055129 :=
  .leaf slice bounds.1

end Direct300.S2561
