import Direct300.Schedule

namespace Direct300.S3588

def slice : Slice := ⟨12839667233, 12843080216, 41764834806, 41776479813, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213312 := by decide +kernel

def plan : Schedule 12839667233 12843080216 41764834806 41776479813 :=
  .leaf slice bounds.1

end Direct300.S3588
