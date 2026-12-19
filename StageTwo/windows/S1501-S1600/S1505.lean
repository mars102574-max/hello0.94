import Direct300.Schedule

namespace Direct300.S1505

def slice : Slice := ⟨5609806314, 5613356385, 17508280165, 17519925174, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221880 := by decide +kernel

def plan : Schedule 5609806314 5613356385 17508280165 17519925174 :=
  .leaf slice bounds.1

end Direct300.S1505
