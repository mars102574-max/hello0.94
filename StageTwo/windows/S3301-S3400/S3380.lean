import Direct300.Schedule

namespace Direct300.S3380

def slice : Slice := ⟨12128826944, 12132249018, 39342672844, 39354317854, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213880 := by decide +kernel

def plan : Schedule 12128826944 12132249018 39342672844 39354317854 :=
  .leaf slice bounds.1

end Direct300.S3380
