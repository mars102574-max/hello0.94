import Direct300.Schedule

namespace Direct300.S3729

def slice : Slice := ⟨13320486109, 13323893251, 43406781131, 43418426143, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212947 := by decide +kernel

def plan : Schedule 13320486109 13323893251 43406781131 43418426143 :=
  .leaf slice bounds.1

end Direct300.S3729
