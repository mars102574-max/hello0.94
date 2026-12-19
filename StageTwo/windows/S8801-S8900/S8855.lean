import Direct300.Schedule

namespace Direct300.S8855

def slice : Slice := ⟨30411031749, 30414312479, 103094346323, 103105990273, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205046 := by decide +kernel

def plan : Schedule 30411031749 30414312479 103094346323 103105990273 :=
  .leaf slice bounds.1

end Direct300.S8855
