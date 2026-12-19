import Direct300.Schedule

namespace Direct300.S3625

def slice : Slice := ⟨12965919551, 12969330978, 42195700153, 42207345163, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213215 := by decide +kernel

def plan : Schedule 12965919551 12969330978 42195700153 42207345163 :=
  .leaf slice bounds.1

end Direct300.S3625
