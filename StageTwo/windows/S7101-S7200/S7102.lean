import Direct300.Schedule

namespace Direct300.S7102

def slice : Slice := ⟨24633562768, 24636874788, 82682503014, 82694146962, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207002 := by decide +kernel

def plan : Schedule 24633562768 24636874788 82682503014 82694146962 :=
  .leaf slice bounds.1

end Direct300.S7102
