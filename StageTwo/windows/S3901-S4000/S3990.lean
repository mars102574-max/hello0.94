import Direct300.Schedule

namespace Direct300.S3990

def slice : Slice := ⟨14208406933, 14211803868, 46446128595, 46457773603, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212309 := by decide +kernel

def plan : Schedule 14208406933 14211803868 46446128595 46457773603 :=
  .leaf slice bounds.1

end Direct300.S3990
