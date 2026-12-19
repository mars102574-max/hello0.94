import Direct300.Schedule

namespace Direct300.S3492

def slice : Slice := ⟨12511821845, 12515238951, 40646913899, 40658558909, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213570 := by decide +kernel

def plan : Schedule 12511821845 12515238951 40646913899 40658558909 :=
  .leaf slice bounds.1

end Direct300.S3492
