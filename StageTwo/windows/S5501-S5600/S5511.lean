import Direct300.Schedule

namespace Direct300.S5511

def slice : Slice := ⟨19336260354, 19339609077, 64156979510, 64168623458, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209296 := by decide +kernel

def plan : Schedule 19336260354 19339609077 64156979510 64168623458 :=
  .leaf slice bounds.1

end Direct300.S5511
