import Direct300.Schedule

namespace Direct300.S3916

def slice : Slice := ⟨13956928386, 13960328140, 45584397896, 45596042906, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212485 := by decide +kernel

def plan : Schedule 13956928386 13960328140 45584397896 45596042906 :=
  .leaf slice bounds.1

end Direct300.S3916
