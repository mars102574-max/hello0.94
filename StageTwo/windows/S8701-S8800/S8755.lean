import Direct300.Schedule

namespace Direct300.S8755

def slice : Slice := ⟨30082878280, 30086160607, 101929951380, 101941595330, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205146 := by decide +kernel

def plan : Schedule 30082878280 30086160607 101929951380 101941595330 :=
  .leaf slice bounds.1

end Direct300.S8755
