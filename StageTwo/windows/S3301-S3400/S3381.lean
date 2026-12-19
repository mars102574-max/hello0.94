import Direct300.Schedule

namespace Direct300.S3381

def slice : Slice := ⟨12132249018, 12135671046, 39354317854, 39365962860, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 213877 := by decide +kernel

def plan : Schedule 12132249018 12135671046 39354317854 39365962860 :=
  .leaf slice bounds.1

end Direct300.S3381
