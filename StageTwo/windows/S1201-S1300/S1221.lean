import Direct300.Schedule

namespace Direct300.S1221

def slice : Slice := ⟨4596838962, 4600423658, 14201097487, 14212742498, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 224044 := by decide +kernel

def plan : Schedule 4596838962 4600423658 14201097487 14212742498 :=
  .leaf slice bounds.1

end Direct300.S1221
