import Direct300.Schedule

namespace Direct300.S3687

def slice : Slice := ⟨13177349369, 13180758225, 42917690737, 42929335746, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213054 := by decide +kernel

def plan : Schedule 13177349369 13180758225 42917690737 42929335746 :=
  .leaf slice bounds.1

end Direct300.S3687
