import Direct300.Schedule

namespace Direct300.S3621

def slice : Slice := ⟨12952273425, 12955685020, 42149120114, 42160765127, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 213225 := by decide +kernel

def plan : Schedule 12952273425 12955685020 42149120114 42160765127 :=
  .leaf slice bounds.1

end Direct300.S3621
