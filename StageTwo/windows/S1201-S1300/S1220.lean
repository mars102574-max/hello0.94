import Direct300.Schedule

namespace Direct300.S1220

def slice : Slice := ⟨4593254129, 4596838962, 14189452476, 14201097487, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 224053 := by decide +kernel

def plan : Schedule 4593254129 4596838962 14189452476 14201097487 :=
  .leaf slice bounds.1

end Direct300.S1220
