import Direct300.Schedule

namespace Direct300.S3340

def slice : Slice := ⟨11991906808, 11995330699, 38876872467, 38888517475, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213994 := by decide +kernel

def plan : Schedule 11991906808 11995330699 38876872467 38888517475 :=
  .leaf slice bounds.1

end Direct300.S3340
