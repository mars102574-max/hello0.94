import Direct300.Schedule

namespace Direct300.S2082

def slice : Slice := ⟨7642200580, 7645698199, 24227450606, 24239095616, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218602 := by decide +kernel

def plan : Schedule 7642200580 7645698199 24227450606 24239095616 :=
  .leaf slice bounds.1

end Direct300.S2082
