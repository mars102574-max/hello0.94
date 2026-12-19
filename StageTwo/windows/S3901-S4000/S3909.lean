import Direct300.Schedule

namespace Direct300.S3909

def slice : Slice := ⟨13933129033, 13936529056, 45502882831, 45514527840, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212502 := by decide +kernel

def plan : Schedule 13933129033 13936529056 45502882831 45514527840 :=
  .leaf slice bounds.1

end Direct300.S3909
