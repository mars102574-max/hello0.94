import Direct300.Schedule

namespace Direct300.S3915

def slice : Slice := ⟨13953528594, 13956928386, 45572752887, 45584397896, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212487 := by decide +kernel

def plan : Schedule 13953528594 13956928386 45572752887 45584397896 :=
  .leaf slice bounds.1

end Direct300.S3915
